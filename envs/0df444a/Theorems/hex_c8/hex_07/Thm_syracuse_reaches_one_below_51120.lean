-- Prove2me | Theorems.hex_c8.hex_07.Thm_syracuse_reaches_one_below_51120
-- name    : syracuse_reaches_one_below_51120
-- status  : Proved
-- author  : @Zexuan Liu
-- created : 2026-09-09T05:21:48.640793+00:00
-- url     : https://prove2.me/theorems/c80717ee-a837-40cc-9b94-99640d693640
-- title:
--   Every odd number below 51120 reaches one under the Syracuse map
-- statement:
--   Let $T$ be the Syracuse map, sending $n$ to the odd part of $3n+1$. For every odd $m$ with $1 \le m \le 51119$ there is a $k \ge 0$ with $T^k(m) = 1$.
--
--   This is one stage of a ladder of verified bounds climbing towards $99780$, which is the small-value threshold at which the margin criterion excludes Syracuse cycles of every period up to $970$. The range is split into stages for two practical reasons: a submitted proof is limited to one megabyte of source and to five minutes of verification, and the whole range in one piece exceeds both by a wide margin.
--
--   Each stage is cheap because it stands on the previous one. Every odd number below $47119$ is already known to reach $1$, so an orbit starting in $[47119, 51119]$ need only be followed until it first drops below $47119$; the earlier result takes over from there. That costs $6773$ orbit facts rather than the full closure down to $1$.
-- source:
--   Collatz mission https://prove2.me/missions/2f34a49f-2016-4de2-9662-fcd1cc96cc67; stage [47119, 51119] of the reach ladder extending syracuse_reaches_one_below_27114 (db1399ea-58b1-4a28-88d6-e0895b5f8397) towards threshold 99781. Orbit data agrees with the standard 3x+1 tables, cf. J. C. Lagarias, The 3x+1 Problem and Its Generalizations, Amer. Math. Monthly 92 (1985), Section 2.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep

theorem syracuse_reaches_one_below_51120 (m : ℕ) (hm : 0 < m) (hodd : Odd m) (hle : m ≤ 51119) :
    ∃ k : ℕ, syracuseStep^[k] m = 1 := by sorry
