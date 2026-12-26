"""NC Coins • Discord rewards bot — Python 3.10+

First run
  1. Run: python -m pip install -U "discord.py>=2.5,<3"
  2. Create an app at https://discord.com/developers/applications
     On its Bot page, enable Server Members Intent. Message Content is optional
     and is not used. Copy the bot token and keep it private.
  3. Install the app to your server with bot and applications.commands scopes.
     Grant View Channels, Send Messages, Embed Links, Attach Files,
     Add Reactions, Manage Roles and Manage Server (invite use counts).
     Put the bot role above the reward roles. Members need Use Application Commands.
  4. Run: python nc_bot.py
     Paste the token at the hidden prompt, or set DISCORD_TOKEN on your host.
     Optional: set TEST_GUILD_ID to register commands only on one test server
     instead of globally. Allow time for Discord to show global commands.
  5. An administrator runs /setup_roles once. The bot creates five dedicated
     Discord roles and assigns one per human member. It never adopts existing
     roles by name. Run setup again to replace deleted ranks. Keep its roles
     below the bot, without channel overrides or extra permissions.
  6. Try /tasks, /balance, /pay, /ranks and /leaderboard. Champions can use
     /custom_role name [color] [friend] for a cosmetic role shared with one
     friend. Reuse the command without a friend to stop sharing.
     Run python nc_bot.py --test for an offline check without a token.

Discord combines permissions. To make perks exclusive, review @everyone,
other roles and channel overrides yourself. Add Reactions allows new reactions.
GIFs use Embed Links and Attach Files, which also allow other uploads.
The bot never changes @everyone or your channel settings.

Keep one instance running. Back up nc_bot.sqlite3 beside this file when stopped.
Only events observed while connected count. There's no message history import.
For invites, share a regular reusable link that you created yourself. Discord
doesn't identify which invite a join used. We compare use counts and skip
ambiguous joins, vanished links, bots and repeat joins seen by the bot.
The three highest positive balances among current members win Champion.
Payments can change those standings. Other ranks use lifetime earnings.
Boosts use the single rank at the start of each event. Fractional message
earnings carry across rank changes and restarts until a whole coin is earned.
Upgrades from the first version preserve accounts, task progress and messages.
"""

import asyncio
import getpass
import logging
import os
import re
import sqlite3
import sys
from collections import defaultdict
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from itertools import islice
from pathlib import Path

try:
    import discord
    from discord import app_commands
    from discord.ext import tasks as background
except ImportError:
    raise SystemExit('Install discord.py first: python -m pip install -U "discord.py>=2.5,<3"')


# Edit these settings for later tests. Changes to task targets are best made
# before their next reset. Each task pays at most once per period.
MESSAGES_PER_NC = 10
RANKS = ((0, "Starter"), (500, "Epic"), (2_000, "Legendary"), (5_000, "Mythic"))
TOP_RANK = "Champion"
TOP_SPOTS = 3
MINIMUM_EARNED = {name: minimum for minimum, name in RANKS}
RANK_NAMES = tuple(MINIMUM_EARNED) + (TOP_RANK,)
# (extra message %, extra monthly %). Higher boosts replace lower ones.
BOOSTS = dict(zip(RANK_NAMES, [(0, 0), (10, 0), (25, 0), (35, 5), (100, 20)]))
UNITS_PER_COIN = MESSAGES_PER_NC * 100
COLOR = 0x5865F2
UTC = timezone.utc
DATABASE = Path(__file__).resolve().with_suffix(".sqlite3")


@dataclass(frozen=True)
class Task:
    period: str
    activity: str
    goal: int
    reward: int

    @property
    def label(self):
        if self.activity == "messages":
            return f"Send {self.goal:,} messages"
        return f"Invite {self.goal:,} new members"


# One task per period and activity. Weeks start on Monday, all times UTC.
TASKS = (
    Task("Daily", "messages", 50, 10),
    Task("Weekly", "messages", 500, 100),
    Task("Monthly", "messages", 10_000, 1_000),
    Task("Monthly", "invites", 10, 500),
)


def task_reward(task, tier):
    bonus = BOOSTS[tier][1] if task.period == "Monthly" else 0
    return task.reward * (100 + bonus) // 100


def periods(now):
    """Return inclusive start and exclusive end for each UTC calendar period."""
    day = now.astimezone(UTC).replace(hour=0, minute=0, second=0, microsecond=0)
    week = day - timedelta(days=day.weekday())
    month = day.replace(day=1)
    return {
        "Daily": (day, day + timedelta(days=1)),
        "Weekly": (week, week + timedelta(days=7)),
        "Monthly": (month, (month + timedelta(days=32)).replace(day=1)),
    }


def rank(earned, position):
    if position is not None and 1 <= position <= TOP_SPOTS:
        return TOP_RANK
    return next(name for minimum, name in reversed(RANKS) if earned >= minimum)


class Economy:
    """All writes for one event commit together. No network calls inside a transaction."""

    def __init__(self, path):
        self.db = sqlite3.connect(path)
        self.db.row_factory = sqlite3.Row
        self.db.executescript("""
            PRAGMA journal_mode=WAL;
            PRAGMA synchronous=NORMAL;
            CREATE TABLE IF NOT EXISTS accounts (
                guild INTEGER, user INTEGER,
                balance INTEGER NOT NULL DEFAULT 0 CHECK(balance >= 0),
                earned INTEGER NOT NULL DEFAULT 0,
                messages INTEGER NOT NULL DEFAULT 0,
                PRIMARY KEY(guild, user)
            );
            CREATE INDEX IF NOT EXISTS by_coins ON accounts(guild, balance DESC, user);
            CREATE TABLE IF NOT EXISTS rank_roles (
                guild INTEGER, tier TEXT, role INTEGER NOT NULL, PRIMARY KEY(guild, tier)
            );
            CREATE TABLE IF NOT EXISTS custom_roles (
                guild INTEGER, owner INTEGER, role INTEGER NOT NULL, friend INTEGER,
                PRIMARY KEY(guild, owner)
            );
            CREATE TABLE IF NOT EXISTS progress (
                guild INTEGER, user INTEGER, period TEXT, activity TEXT, start TEXT,
                amount INTEGER NOT NULL DEFAULT 0, paid INTEGER NOT NULL DEFAULT 0,
                PRIMARY KEY(guild, user, period, activity, start)
            );
            CREATE TABLE IF NOT EXISTS seen (
                guild INTEGER, user INTEGER, PRIMARY KEY(guild, user)
            );
            CREATE TABLE IF NOT EXISTS payments (
                interaction INTEGER PRIMARY KEY, guild INTEGER, sender INTEGER,
                recipient INTEGER, amount INTEGER CHECK(amount > 0)
            );
        """)

        # Migrate the original database once, retaining partial sets of 10 messages.
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            if "credit" not in {r[1] for r in self.db.execute("PRAGMA table_info(accounts)")}:
                self.db.execute("ALTER TABLE accounts ADD COLUMN credit INTEGER NOT NULL DEFAULT 0")
                self.db.execute("UPDATE accounts SET credit=(messages % ?) * 100", (MESSAGES_PER_NC,))

    def _ensure(self, guild, user):
        self.db.execute("INSERT OR IGNORE INTO accounts(guild,user) VALUES(?,?)",
                        (guild, user))

    def account(self, guild, user):
        row = self.db.execute("SELECT * FROM accounts WHERE guild=? AND user=?",
                              (guild, user)).fetchone()
        return row or {"balance": 0, "earned": 0, "messages": 0, "credit": 0}

    def leaders(self, guild):
        # Discord's member cache excludes people who have left the server.
        rows = self.db.execute("""
            SELECT user,balance FROM accounts WHERE guild=? AND balance>0
            ORDER BY balance DESC, user ASC
        """, (guild.id,))
        for row in rows:
            member = guild.get_member(row["user"])
            if member and not member.bot:
                yield member, row["balance"]

    def position(self, guild, user):
        return next((i for i, (member, _) in enumerate(self.leaders(guild), 1)
                     if member.id == user), None)

    def champions(self, guild):
        return {m.id for m, _ in islice(self.leaders(guild), TOP_SPOTS)}

    def tier(self, guild, user, top=None):
        if top is None:
            top = self.champions(guild)
        if user in top:
            return TOP_RANK
        return rank(self.account(guild.id, user)["earned"], None)

    def _key(self, guild, user, task, calendar):
        start = calendar[task.period][0].date().isoformat()
        return guild, user, task.period, task.activity, start

    def progress(self, guild, user, task, calendar):
        row = self.db.execute("""
            SELECT amount,paid FROM progress
            WHERE guild=? AND user=? AND period=? AND activity=? AND start=?
        """, self._key(guild, user, task, calendar)).fetchone()
        return tuple(row) if row else (0, 0)

    def _record(self, server, user, activity, when):
        guild = server.id
        tier = self.tier(server, user)
        self._ensure(guild, user)
        calendar = periods(when)
        reward = 0
        if activity == "messages":
            credit = self.account(guild, user)["credit"] + 100 + BOOSTS[tier][0]
            reward, credit = divmod(credit, UNITS_PER_COIN)
            self.db.execute("""
                UPDATE accounts SET messages=messages+1,credit=? WHERE guild=? AND user=?
            """, (credit, guild, user))
        for task in TASKS:
            if task.activity != activity:
                continue
            key = self._key(guild, user, task, calendar)
            self.db.execute("""
                INSERT INTO progress(guild,user,period,activity,start,amount)
                VALUES(?,?,?,?,?,1)
                ON CONFLICT(guild,user,period,activity,start)
                DO UPDATE SET amount=amount+1
            """, key)
            coins = task_reward(task, tier)
            paid = self.db.execute("""
                UPDATE progress SET paid=?
                WHERE guild=? AND user=? AND period=? AND activity=? AND start=?
                AND amount>=? AND paid=0
            """, (coins, *key, task.goal))
            if paid.rowcount:
                reward += coins
        if reward:
            self.db.execute("""
                UPDATE accounts SET balance=balance+?,earned=earned+?
                WHERE guild=? AND user=?
            """, (reward, reward, guild, user))
        return reward

    def message(self, guild, user, when):
        with self.db:
            return self._record(guild, user, "messages", when)

    def remember_members(self, guild):
        with self.db:
            self.db.executemany("INSERT OR IGNORE INTO seen VALUES(?,?)",
                                ((guild.id, m.id) for m in guild.members if not m.bot))

    def join(self, guild, newcomer, inviter, when):
        with self.db:
            first = self.db.execute("INSERT OR IGNORE INTO seen VALUES(?,?)",
                                    (guild.id, newcomer)).rowcount
            if first and inviter and inviter != newcomer:
                return self._record(guild, inviter, "invites", when)
        return 0

    def pay(self, guild, sender, recipient, amount, interaction):
        if sender == recipient or amount <= 0:
            raise ValueError("Choose another member and a positive amount.")
        with self.db:
            payment = self.db.execute("""
                INSERT OR IGNORE INTO payments VALUES(?,?,?,?,?)
            """, (interaction, guild, sender, recipient, amount))
            if not payment.rowcount:
                raise ValueError("This payment was already processed.")
            debit = self.db.execute("""
                UPDATE accounts SET balance=balance-?
                WHERE guild=? AND user=? AND balance>=?
            """, (amount, guild, sender, amount))
            if not debit.rowcount:
                raise ValueError("You don't have enough NC Coins. Check /balance.")
            self._ensure(guild, recipient)
            self.db.execute("UPDATE accounts SET balance=balance+? WHERE guild=? AND user=?",
                            (amount, guild, recipient))


def invite_owner(previous, current):
    """Map a single observed use to its creator, or return None if uncertain."""
    if previous is None or current is None:
        return None
    changes = []
    for code, (uses, owner) in current.items():
        old_uses = previous.get(code, (0, None))[0]
        if uses > old_uses:
            changes.append((uses - old_uses, owner))
    if len(changes) == 1 and changes[0][0] == 1:
        return changes[0][1]
    return None


def task_embed(economy, guild, member, tracking, now):
    info = economy.account(guild.id, member.id)
    calendar = periods(now)
    tier = economy.tier(guild, member.id)
    message_boost, monthly_boost = BOOSTS[tier]
    rate = 100 + message_boost
    left = (UNITS_PER_COIN - info["credit"] + rate - 1) // rate
    unit = "message" if left == 1 else "messages"
    embed = discord.Embed(
        title="Task progress",
        description=f"**{info['balance']:,} NC Coins** available  •  {left} more {unit} for +1 coin\n"
                    f"**{tier}**  ·  Messages +{message_boost}%  ·  Monthly +{monthly_boost}%",
        color=COLOR, timestamp=now,
    )
    embed.set_author(name=member.display_name, icon_url=member.display_avatar.url)
    for period, (_, reset) in calendar.items():
        lines = []
        for task in TASKS:
            if task.period != period:
                continue
            count, paid = economy.progress(guild.id, member.id, task, calendar)
            count = min(count, task.goal)
            filled = 10 * count // task.goal
            bar = "▰" * filled + "▱" * (10 - filled)
            status = f"✅ +{paid:,} NC Coins paid" if paid else f"+{task_reward(task, tier):,} NC Coins"
            lines.append(f"**{task.label}**  •  {status}\n"
                         f"`{bar}`  {count:,} / {task.goal:,}")
        embed.add_field(name=f"{period}  ·  Resets <t:{int(reset.timestamp())}:R>",
                        value="\n\n".join(lines), inline=False)
    if not tracking:
        embed.add_field(name="Invite tracking unavailable",
                        value="Check Manage Server permission and allow time for the bot to connect.",
                        inline=False)
    embed.set_footer(text="Automatic rewards • Midnight UTC resets • Reopen with /tasks")
    return embed


def rank_permissions(tier):
    media = tier != RANK_NAMES[0]
    return discord.Permissions(add_reactions=True, embed_links=media, attach_files=media)


class RoleManager:
    """Only assign or delete IDs the bot created. Serialize role changes per server."""

    def __init__(self, economy):
        self.economy = economy
        self.db = economy.db
        self.locks = defaultdict(asyncio.Lock)
        self.pending = defaultdict(set)
        self.refresh = set()
        self.previous_top = {}

    def changed(self, guild, *users):
        self.pending[guild.id].update(users)

    def rank_ids(self, guild):
        return dict(self.db.execute("SELECT tier,role FROM rank_roles WHERE guild=?", (guild.id,)))

    @staticmethod
    def check_permissions(guild):
        if not guild.me.guild_permissions.manage_roles:
            raise ValueError("Grant the bot Manage Roles and move its role above the reward roles.")

    @staticmethod
    def validate(guild, role, permissions):
        if not role.is_assignable():
            raise ValueError(f"Move the bot role above {role.mention}.")
        if role.permissions != permissions or any(role in c.overwrites for c in guild.channels):
            raise ValueError(f"Unexpected permissions on {role.mention}. Check its permissions "
                             "and remove channel overrides before syncing.")

    async def setup(self, guild):
        async with self.locks[guild.id]:
            self.check_permissions(guild)
            if not rank_permissions(TOP_RANK) <= guild.me.guild_permissions:
                raise ValueError("Give the bot Add Reactions, Embed Links and Attach Files.")
            ids = self.rank_ids(guild)
            for tier in RANK_NAMES:
                role = guild.get_role(ids[tier]) if tier in ids else None
                perms = rank_permissions(tier)
                if role is None:
                    role = await guild.create_role(name=tier, permissions=perms,
                                                   reason="NC Coins rank setup")
                    with self.db:
                        self.db.execute("INSERT OR REPLACE INTO rank_roles VALUES(?,?,?)",
                                        (guild.id, tier, role.id))
                self.validate(guild, role, perms)
            self.refresh.add(guild.id)

    def customs(self, guild):
        return self.db.execute("SELECT * FROM custom_roles WHERE guild=?", (guild.id,)).fetchall()

    async def delete_custom(self, guild, row):
        role = guild.get_role(row["role"])
        if role:
            try:
                await role.delete(reason="NC Coins • Champion role expired or removed")
            except discord.NotFound:
                pass
        with self.db:
            self.db.execute("DELETE FROM custom_roles WHERE guild=? AND owner=?",
                            (guild.id, row["owner"]))

    async def update_holders(self, guild, role, owner, friend, previous=None):
        self.validate(guild, role, discord.Permissions.none())
        allowed = {owner, friend} - {None}
        holders = {m.id for m in role.members}
        # Remove a previous friend before granting the role to a new one.
        for uid in (holders | {previous}) - allowed - {None}:
            member = guild.get_member(uid)
            if member:
                await member.remove_roles(role, reason="NC Coins • Sharing ended")
        for uid in allowed - holders:
            member = guild.get_member(uid)
            if member and not member.bot:
                await member.add_roles(role, reason="NC Coins • Champion cosmetic")

    async def customize(self, guild, owner, name, color, friend):
        name = " ".join(name.split())
        if not name or not name.isprintable() or any(c in name for c in "@<>"):
            raise ValueError("Use a visible role name without @, < or >.")
        if not re.fullmatch(r"#?[0-9a-fA-F]{6}", color):
            raise ValueError("Enter a six-digit hex color such as #5865F2.")
        if friend and (friend.id == owner or friend.bot):
            raise ValueError("Choose another human member as your friend.")
        friend_id = friend.id if friend else None
        async with self.locks[guild.id]:
            self.check_permissions(guild)
            if len(self.rank_ids(guild)) != len(RANK_NAMES):
                raise ValueError("Ask an administrator to run /setup_roles first.")
            if owner not in self.economy.champions(guild):
                raise ValueError("Only the three current Champions can use /custom_role.")
            row = next((r for r in self.customs(guild) if r["owner"] == owner), None)
            role = guild.get_role(row["role"]) if row else None
            options = dict(name=f"★ {name}", color=discord.Colour(int(color.lstrip("#"), 16)),
                           permissions=discord.Permissions.none(), mentionable=False,
                           hoist=False, reason=f"NC Coins • Champion {owner}")
            if role is None:
                role = await guild.create_role(**options)
            else:
                self.validate(guild, role, discord.Permissions.none())
                role = await role.edit(**options)
            with self.db:
                self.db.execute("INSERT OR REPLACE INTO custom_roles VALUES(?,?,?,?)",
                                (guild.id, owner, role.id, friend_id))
            self.changed(guild, owner)
            if owner not in self.economy.champions(guild):
                await self.delete_custom(guild, {"role": role.id, "owner": owner})
                raise ValueError("Your leaderboard position changed. Check /leaderboard.")
            await self.update_holders(guild, role, owner, friend_id, row["friend"] if row else None)
            return role

    async def sync(self, guild, full=False):
        gid = guild.id
        full = full or gid in self.refresh
        if not full and not self.pending.get(gid):
            return
        async with self.locks[gid]:
            changed = self.pending.pop(gid, set())
            self.refresh.discard(gid)
            ids = self.rank_ids(guild)
            if not ids:
                return
            self.check_permissions(guild)
            # Do not infer lost positions from an incomplete startup member list.
            if not guild.chunked:
                await guild.chunk(cache=True)
                if not guild.chunked:
                    self.refresh.add(gid)
                    return
            top = self.economy.champions(guild)
            old = self.previous_top.get(gid, set())
            self.previous_top[gid] = top
            for row in self.customs(guild):
                role = guild.get_role(row["role"])
                try:
                    if row["owner"] not in top or not role:
                        await self.delete_custom(guild, row)
                    elif full or row["owner"] in changed or row["friend"] in changed:
                        await self.update_holders(guild, role, row["owner"], row["friend"])
                except (discord.HTTPException, ValueError) as exc:
                    logging.warning("Custom role %s could not sync: %s", row["role"], exc)

            roles = {tier: guild.get_role(rid) for tier, rid in ids.items()}
            if set(roles) != set(RANK_NAMES) or not all(roles.values()):
                logging.warning("Missing rank roles in %s. Run /setup_roles.", gid)
                return
            for tier, role in roles.items():
                self.validate(guild, role, rank_permissions(tier))
            priority = (old - top) | (top - old)
            users = list(old - top) + list(top - old) + list(changed - priority)
            if full:
                scheduled = set(users)
                users.extend(m.id for m in guild.members if m.id not in scheduled and not m.bot)
            # Yield between batches on large servers so that new standings and
            # expiring custom roles are checked during initial role assignment.
            edits = 0
            for index, uid in enumerate(users):
                if edits >= 25:
                    self.pending[gid].update(users[index:])
                    break
                member = guild.get_member(uid)
                if not member or member.bot:
                    continue
                target = roles[self.economy.tier(guild, uid, top)]
                try:
                    for role in member.roles:
                        if role.id in ids.values() and role.id != target.id:
                            edits += 1
                            await member.remove_roles(role, reason="NC Coins • Rank changed")
                    if target not in member.roles:
                        edits += 1
                        await member.add_roles(target, reason="NC Coins • Current rank")
                except discord.HTTPException as exc:
                    logging.warning("Could not update ranks for member %s: %s", uid, exc)


class RewardsClient(discord.Client):
    def __init__(self, economy, test_guild=None):
        intents = discord.Intents.none()
        intents.guilds = intents.members = intents.guild_messages = True
        super().__init__(intents=intents, allowed_mentions=discord.AllowedMentions.none())
        self.tree = app_commands.CommandTree(self)
        self.economy = economy
        self.test_guild = test_guild
        self.snapshots = {}
        self.locks = defaultdict(asyncio.Lock)
        self.roles = RoleManager(economy)
        add_commands(self)

    async def setup_hook(self):
        self.role_updates.start()
        if self.test_guild:
            target = discord.Object(id=self.test_guild)
            self.tree.copy_global_to(guild=target)
            await self.tree.sync(guild=target)
        else:
            await self.tree.sync()

    @background.loop(seconds=5)
    async def role_updates(self):
        if not self.is_ready():
            return
        full = self.role_updates.current_loop % 60 == 0
        for guild in self.guilds:
            if self.enabled(guild) and not guild.unavailable:
                try:
                    await self.roles.sync(guild, full=full)
                except Exception:
                    logging.exception("Role sync failed for %s. Will retry.", guild.id)
                    self.roles.refresh.add(guild.id)

    async def close(self):
        self.role_updates.cancel()
        await super().close()

    def enabled(self, guild):
        return guild is not None and (not self.test_guild or guild.id == self.test_guild)

    async def snapshot(self, guild):
        try:
            links = await guild.invites()
        except discord.HTTPException as exc:
            logging.warning("Invite tracking unavailable for server %s: %s", guild.id, exc)
            return None
        return {link.code: (link.uses or 0, link.inviter.id if link.inviter else None)
                for link in links}

    async def prime(self, guild):
        if self.enabled(guild) and not guild.unavailable:
            self.roles.refresh.add(guild.id)
            async with self.locks[guild.id]:
                self.economy.remember_members(guild)
                self.snapshots[guild.id] = await self.snapshot(guild)

    async def on_ready(self):
        print(f"Connected as {self.user}. Try /tasks in Discord.", flush=True)
        for guild in self.guilds:
            await self.prime(guild)

    async def on_guild_join(self, guild):
        await self.prime(guild)

    async def on_guild_available(self, guild):
        if self.is_ready():
            await self.prime(guild)

    async def on_member_join(self, member):
        guild = member.guild
        if not self.enabled(guild) or member.bot:
            return
        self.roles.changed(guild, member.id)
        when = member.joined_at or discord.utils.utcnow()
        async with self.locks[guild.id]:
            current = await self.snapshot(guild)
            owner = invite_owner(self.snapshots.get(guild.id), current)
            self.snapshots[guild.id] = current
            inviter = guild.get_member(owner) if owner else None
            if self.economy.join(guild, member.id,
                                 inviter.id if inviter and not inviter.bot else None, when):
                self.roles.changed(guild, inviter.id)

    async def on_member_remove(self, member):
        if self.enabled(member.guild) and not member.bot:
            self.roles.changed(member.guild, member.id)

    async def on_message(self, message):
        if (self.enabled(message.guild) and not message.author.bot
                and message.webhook_id is None
                and message.type in (discord.MessageType.default, discord.MessageType.reply)):
            if self.economy.message(message.guild, message.author.id, message.created_at):
                self.roles.changed(message.guild, message.author.id)

    def dashboard(self, interaction):
        return task_embed(self.economy, interaction.guild, interaction.user,
                          self.snapshots.get(interaction.guild_id) is not None,
                          discord.utils.utcnow())


class TaskView(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=600)

    @discord.ui.button(label="Refresh progress", style=discord.ButtonStyle.primary)
    async def refresh(self, interaction: discord.Interaction, button: discord.ui.Button):
        await interaction.response.edit_message(embed=interaction.client.dashboard(interaction))


def add_commands(client):
    tree = client.tree
    economy = client.economy

    @tree.command(name="tasks", description="Check daily, weekly and monthly NC Coins rewards.")
    @app_commands.guild_only()
    async def tasks(interaction: discord.Interaction):
        await interaction.response.send_message(embed=client.dashboard(interaction),
                                                view=TaskView(), ephemeral=True)

    @tree.command(name="balance", description="See your NC Coins balance and rank, or another member's.")
    @app_commands.guild_only()
    async def balance(interaction: discord.Interaction, member: discord.Member | None = None):
        member = member or interaction.user
        info = economy.account(interaction.guild_id, member.id)
        place = economy.position(interaction.guild, member.id)
        tier = rank(info["earned"], place)
        embed = discord.Embed(title=f"{info['balance']:,} NC Coins", color=COLOR)
        embed.set_author(name=member.display_name, icon_url=member.display_avatar.url)
        embed.add_field(name="Rank", value=tier)
        embed.add_field(name="Leaderboard", value=f"#{place}" if place else "Unplaced")
        embed.add_field(name="Lifetime earnings", value=f"{info['earned']:,} NC Coins")
        await interaction.response.send_message(embed=embed)

    @tree.command(name="pay", description="Transfer NC Coins from your balance to another server member.")
    @app_commands.guild_only()
    async def pay(interaction: discord.Interaction, member: discord.Member,
                  amount: app_commands.Range[int, 1, 1_000_000_000]):
        if member.bot:
            await interaction.response.send_message("Choose a human member.", ephemeral=True)
            return
        try:
            economy.pay(interaction.guild_id, interaction.user.id, member.id,
                        amount, interaction.id)
        except ValueError as exc:
            await interaction.response.send_message(str(exc), ephemeral=True)
            return
        client.roles.changed(interaction.guild, interaction.user.id, member.id)
        await interaction.response.send_message(
            f"{interaction.user.mention} sent **{amount:,} NC Coins** to {member.mention}.")

    @tree.command(name="leaderboard", description="Show this server's ten highest NC Coins balances.")
    @app_commands.guild_only()
    async def leaderboard(interaction: discord.Interaction):
        lines = []
        for i, (member, balance) in enumerate(economy.leaders(interaction.guild), 1):
            tier = rank(economy.account(interaction.guild_id, member.id)["earned"], i)
            lines.append(f"**{i}.** {member.mention}  ·  **{balance:,} NC Coins**  ·  {tier}")
            if i == 10:
                break
        embed = discord.Embed(title="NC Coins leaderboard", color=COLOR,
                              description="\n".join(lines) or "Get your first coin to appear here.")
        embed.set_footer(text="Current balances • Payments change standings • Lower user ID wins a tie")
        await interaction.response.send_message(embed=embed)

    @tree.command(name="ranks", description="See the five ranks and how to earn them.")
    @app_commands.guild_only()
    async def ranks(interaction: discord.Interaction):
        embed = discord.Embed(title="Rank perks", color=COLOR,
                              description="Earn NC Coins to unlock ranks. Only your highest boost applies.")
        for tier in RANK_NAMES:
            msg, monthly = BOOSTS[tier]
            requirement = (f"Top {TOP_SPOTS} by current balance" if tier == TOP_RANK
                           else f"{MINIMUM_EARNED[tier]:,} NC Coins earned")
            perks = ["Reactions"]
            if tier != RANK_NAMES[0]:
                perks.extend(["Embeds", "GIFs & files"])
            if msg:
                perks.append(f"+{msg}% per message")
            if monthly:
                perks.append(f"+{monthly}% monthly tasks")
            if tier == TOP_RANK:
                perks.append("/custom_role for you and one friend")
            embed.add_field(name=f"{tier}  ·  {requirement}", value=" • ".join(perks), inline=False)
        embed.set_footer(text="Champion perks expire when you leave the top three.")
        await interaction.response.send_message(embed=embed)

    @tree.command(name="setup_roles", description="Create or repair the five NC Coins roles (administrator).")
    @app_commands.guild_only()
    @app_commands.default_permissions(administrator=True)
    async def setup_roles(interaction: discord.Interaction):
        if not interaction.permissions.administrator:
            await interaction.response.send_message("Only administrators can set up roles.", ephemeral=True)
            return
        await interaction.response.defer(ephemeral=True, thinking=True)
        try:
            await client.roles.setup(interaction.guild)
            message = ("The five roles are ready. Member updates are queued. "
                       "Check @everyone and channel overrides if perks should be exclusive.")
        except ValueError as exc:
            message = str(exc)
        except discord.HTTPException as exc:
            message = f"Discord could not set up roles. Check Manage Roles and role order. {exc}"
        await interaction.followup.send(message, ephemeral=True)

    @tree.command(name="custom_role", description="Champions can create or edit a cosmetic role for themselves and one friend.")
    @app_commands.guild_only()
    @app_commands.describe(name="Your custom role name", color="Hex color, e.g. #5865F2",
                           friend="One friend to share with. Leave blank to stop sharing.")
    async def custom_role(interaction: discord.Interaction, name: app_commands.Range[str, 1, 50],
                          color: str = "#5865F2", friend: discord.Member | None = None):
        await interaction.response.defer(ephemeral=True, thinking=True)
        try:
            role = await client.roles.customize(interaction.guild, interaction.user.id, name, color, friend)
            sharing = f" and {friend.mention}" if friend else ""
            message = (f"{role.mention} is active for you{sharing}. "
                       "It expires if you leave the top three.")
        except ValueError as exc:
            message = str(exc)
        except discord.HTTPException as exc:
            message = f"Discord could not update the role. Check Manage Roles and role order. {exc}"
        await interaction.followup.send(message, ephemeral=True)


def self_test():
    """Run the default schedule against in-memory accounts without connecting."""
    from types import SimpleNamespace

    db = Economy(":memory:")
    now = datetime(2026, 1, 31, 12, tzinfo=UTC)
    guild = SimpleNamespace(id=1, get_member=lambda uid: SimpleNamespace(id=uid, bot=False))
    with db.db:
        # Three seeded leaders keep the other members in their regular ranks.
        for uid in (1, 2, 3):
            db.db.execute("INSERT INTO accounts(guild,user,balance) VALUES(1,?,100000)", (uid,))
        for uid, (minimum, _) in enumerate(RANKS, 10):
            db.db.execute("INSERT INTO accounts(guild,user,earned) VALUES(1,?,?)", (uid, minimum))
    for uid, expected in [(10, 20), (11, 22), (12, 25), (13, 27), (1, 40)]:
        assert sum(db.message(guild, uid, now) for _ in range(200)) == expected + 10
    for uid, expected in [(13, 525), (1, 600), (10, 500)]:
        for newcomer in range(10):
            payout = db.join(guild, uid * 100 + newcomer, uid, now)
            assert payout == (expected if newcomer == 9 else 0)
        assert db.join(guild, uid * 100, uid, now) == 0
    for uid, expected in [(13, 1050), (1, 1200)]:
        for i in range(201, 10_001):
            payout = db.message(guild, uid, now)
            if i == 500:
                assert payout in (100, 101)
        assert payout == expected + 1
        assert db.message(guild, uid, now) == 0
    assert db.champions(guild) == {1, 2, 3}
    db.pay(1, 1, 10, 100000, 42)
    assert db.champions(guild) == {10, 2, 3}
    assert db.account(1, 10)["earned"] == 530
    assert db.account(2, 10)["balance"] == 0
    for recipient, amount, event in [(1, 1, 43), (10, 999999, 44), (10, 1, 42)]:
        try:
            db.pay(1, 1, recipient, amount, event)
        except ValueError:
            continue
        raise AssertionError("Invalid transfer succeeded")
    tomorrow = periods(now + timedelta(days=1))
    assert [db.progress(1, 13, t, tomorrow)[0] for t in TASKS] == [0, 10001, 0, 0]
    monday = periods(now + timedelta(days=2))
    assert all(db.progress(1, 13, t, monday) == (0, 0) for t in TASKS)
    assert invite_owner({}, {"x": (1, 100)}) == 100
    assert invite_owner({}, {"x": (1, 100), "y": (1, 101)}) is None
    client = RewardsClient(db)
    assert len(client.tree.get_commands()) == 7
    db.db.close()
    print("Passed: all five rates, monthly boosts, invites, transfers, standings, resets and commands.")


def main():
    if "--test" in sys.argv:
        self_test()
        return
    token = os.getenv("DISCORD_TOKEN") or getpass.getpass("Discord bot token (hidden): ")
    if not token.strip():
        raise SystemExit("Provide a Discord bot token to start.")
    test_guild = int(os.getenv("TEST_GUILD_ID") or 0)
    economy = Economy(DATABASE)
    try:
        RewardsClient(economy, test_guild).run(token.strip())
    except discord.PrivilegedIntentsRequired:
        raise SystemExit("Enable Server Members Intent in the Discord Developer Portal.")
    except discord.LoginFailure:
        raise SystemExit("Check the bot token from the Bot page in the Developer Portal.")
    finally:
        economy.db.close()


if __name__ == "__main__":
    main()
