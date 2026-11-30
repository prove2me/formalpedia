-- Prove2me | Theorems.hex_4e.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c051
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c051
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T10:59:57.232046+00:00
-- url     : https://prove2.me/theorems/4e4b8256-9072-47b1-af51-8433b0ea6551
-- title:
--   Hlawka collision chart 52 excluded on [4, 33/8]
-- statement:
--   For $p\in[4,33/8]$, there is no normalized triple in the ordered chart with $k=3667/2500$, $A=37167/20000$, $d=37991/50000$, coordinate orders [[0, 1, 2], [0, 1, 2], [1, 0, 2]], and signs [[1, 1, 1], [-1, -1, -1], [-1, -1, -1]].
--   The chart requires $\sum_i\|X_i\|_p=3$, $\|X_i\|_p\le T$, $1\le T\le A$, and $T-kP\le3-6k$, where $T=\|\sum_iX_i\|_p$ and $P=\sum_i\|\sum_{j\ne i}X_j\|_p$.
--   Within each pair, the three signed coordinates are nonnegative in decreasing order, and the largest is at least $d$ times the pair norm. Coordinate indices are zero-based. This excludes one repeated-dominant-coordinate chart; no distinctness assumption is used.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c051 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![0, 1, 2], ![1, 0, 2]] ![![true, true, true], ![false, false, false], ![false, false, false]]) : False := by sorry
