-- Prove2me | Theorems.hex_bb.hex_0b.Thm_syracuse_descends_range_1605001_1607001
-- name    : syracuse_descends_range_1605001_1607001
-- status  : Proved
-- author  : @Zexuan Liu
-- created : 2026-09-09T23:33:32.844155+00:00
-- url     : https://prove2.me/theorems/bb0bc8af-56dd-42f6-be81-478b19a1b90c
-- title:
--   Syracuse descent for odd numbers between 1605001 and 1607001
-- statement:
--   Let $T$ be the Syracuse map, sending $n$ to the odd part of $3n+1$. For every odd $m$ with $1605001 \le m \le 1607001$, some iterate of $T$ falls strictly below $m$:
--   $$\exists\, t \ge 0 : \quad T^t(m) < m .$$
--
--   This is a descent statement rather than a convergence statement — nothing is claimed about where the orbit eventually goes, only that it dips below its starting point — and that is precisely the strength cycle exclusion needs, since the minimum of a nontrivial cycle can never descend.
--
--   Each orbit is followed only until its first drop below $1605001$, which is automatically below $m$, instead of all the way to $1$. Half the range needs no orbit data at all: if $m \equiv 1 \pmod 4$ then $4 \mid 3m+1$, so $T(m) \le (3m+1)/4 < m$ in a single step. Only the residues $m \equiv 3 \pmod 4$ require explicit data, here $3073$ step facts.
--
--   This lemma is one stage of a ladder raising the cycle-minimum threshold from $1505449$ to $1883432$. The stages are mutually independent — none imports another — so they may be checked in any order or concurrently.
-- source:
--   Collatz mission https://prove2.me/missions/2f34a49f-2016-4de2-9662-fcd1cc96cc67; descent range [1605001, 1607001], one independent stage of the ladder raising the cycle-minimum threshold from 1505449 to 1883432.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep

theorem syracuse_descends_range_1605001_1607001 (m : ℕ) (hlo : 1605001 ≤ m) (hhi : m ≤ 1607001) (hodd : Odd m) :
    ∃ t : ℕ, syracuseStep^[t] m < m := by sorry
