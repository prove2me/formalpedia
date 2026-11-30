-- Prove2me | Theorems.hex_71.hex_7d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c302061
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:23:54.699427+00:00
-- url     : https://prove2.me/theorems/717d198a-c562-48ff-ad92-620ad7e23bf3
-- title:
--   Hlawka ordered sign chart 292062 excluded
-- statement:
--   For real exponents in $[65/16,131/32]$, the normalized ordered chart displayed formally is impossible.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c302061 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]]) : False := by sorry
