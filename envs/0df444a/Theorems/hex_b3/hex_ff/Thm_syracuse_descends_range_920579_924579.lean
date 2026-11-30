-- Prove2me | Theorems.hex_b3.hex_ff.Thm_syracuse_descends_range_920579_924579
-- name    : syracuse_descends_range_920579_924579
-- status  : Proved
-- author  : @Zexuan Liu
-- created : 2026-09-09T20:05:55.463994+00:00
-- url     : https://prove2.me/theorems/b3ff1a14-9a8c-43f3-b544-ed0d93f0fdfb
-- title:
--   Syracuse descent for odd numbers between 920579 and 924579
-- statement:
--   Let $T$ be the Syracuse map, sending $n$ to the odd part of $3n+1$. For every odd $m$ with $920579 \le m \le 924579$, some iterate of $T$ falls strictly below $m$:
--   $$\exists\, t \ge 0 : \quad T^t(m) < m .$$
--
--   This is a descent statement rather than a convergence statement: nothing is claimed about where the orbit eventually goes, only that it dips below its starting point. That is precisely the strength cycle exclusion needs, since the minimum of a nontrivial cycle can never descend.
--
--   Descent also keeps the certificate small. Each orbit is followed only until its first drop below $920579$ — automatically below $m$ — instead of all the way to $1$, and half the range needs no orbit data at all: if $m \equiv 1 \pmod 4$ then $4 \mid 3m+1$, so $T(m) \le (3m+1)/4 < m$ in a single step. Only the residues $m \equiv 3 \pmod 4$ require explicit data, here $5837$ step facts.
--
--   This lemma is one stage of a ladder raising the cycle-minimum threshold from $860564$ to $1166400$. The stages are mutually independent — none imports another — so they may be checked in any order or concurrently.
-- source:
--   Collatz mission https://prove2.me/missions/2f34a49f-2016-4de2-9662-fcd1cc96cc67; descent range [920579, 924579], one independent stage of the ladder raising the cycle-minimum threshold from 860564 to 1166400. Cf. J. C. Lagarias, Amer. Math. Monthly 92 (1985), Section 2.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep

theorem syracuse_descends_range_920579_924579 (m : ℕ) (hlo : 920579 ≤ m) (hhi : m ≤ 924579) (hodd : Odd m) :
    ∃ t : ℕ, syracuseStep^[t] m < m := by sorry
