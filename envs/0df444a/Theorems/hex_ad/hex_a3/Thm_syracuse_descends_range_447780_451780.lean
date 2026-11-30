-- Prove2me | Theorems.hex_ad.hex_a3.Thm_syracuse_descends_range_447780_451780
-- name    : syracuse_descends_range_447780_451780
-- status  : Proved
-- author  : @Zexuan Liu
-- created : 2026-09-09T17:35:07.668068+00:00
-- url     : https://prove2.me/theorems/ada357fd-86fa-4645-b1d4-75995e790a9e
-- title:
--   Syracuse descent for odd numbers between 447780 and 451780
-- statement:
--   Let $T$ be the Syracuse map, sending $n$ to the odd part of $3n+1$. For every odd $m$ with $447780 \le m \le 451780$, some iterate of $T$ falls strictly below $m$:
--   $$\exists\, t \ge 0 : \quad T^t(m) < m .$$
--
--   This is a descent statement, not a convergence statement: nothing is claimed about where the orbit eventually goes, only that it dips below its starting point. That is exactly the strength cycle exclusion needs, since the minimum of a nontrivial cycle can never descend.
--
--   Descent is also what keeps the certificate small. Each orbit is followed only until its first drop below $447780$ — automatically below $m$ — rather than all the way to $1$, and half the range needs no orbit data at all: if $m \equiv 1 \pmod 4$ then $4 \mid 3m+1$, so $T(m) \le (3m+1)/4 < m$ in one step. Only the residues $m \equiv 3 \pmod 4$ require explicit data, here $5971$ step facts.
--
--   This lemma is one stage of a ladder raising the cycle-minimum threshold from $330750$ to $583288$. The stages are mutually independent: none imports another, so they can be checked in any order or concurrently.
-- source:
--   Collatz mission https://prove2.me/missions/2f34a49f-2016-4de2-9662-fcd1cc96cc67; descent range [447780, 451780], one independent stage of the ladder raising the cycle-minimum threshold from 330750 to 583288. Cf. J. C. Lagarias, The 3x+1 Problem and Its Generalizations, Amer. Math. Monthly 92 (1985), Section 2.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep

theorem syracuse_descends_range_447780_451780 (m : ℕ) (hlo : 447780 ≤ m) (hhi : m ≤ 451780) (hodd : Odd m) :
    ∃ t : ℕ, syracuseStep^[t] m < m := by sorry
