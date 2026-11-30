-- Prove2me | Theorems.hex_d7.hex_2b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304039
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304039
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:29:27.030915+00:00
-- url     : https://prove2.me/theorems/d72bcffc-5f0f-4209-a9e0-405cf44e8d18
-- title:
--   Hlawka ordered sign chart 294040 excluded
-- statement:
--   For real exponents in $[33/8,17/4]$, the normalized ordered chart displayed formally is impossible.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304039 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, true, true]]) : False := by sorry
