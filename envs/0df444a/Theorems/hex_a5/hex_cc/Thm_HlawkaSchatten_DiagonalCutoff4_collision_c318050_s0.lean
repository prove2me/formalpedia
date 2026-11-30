-- Prove2me | Theorems.hex_a5.hex_cc.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c318050_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c318050_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:27:48.835136+00:00
-- url     : https://prove2.me/theorems/a5cca320-31d6-434f-9ce2-24a131b0ab04
-- title:
--   Hlawka collision chart 318051, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[39/8,5]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c318050_s0 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, false]]) : (0 : ℝ) ≤ ((19033/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(19033/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(7029/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(7029/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-7799/12500 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-7799/12500 : ℝ)*X 1 2) := by sorry
