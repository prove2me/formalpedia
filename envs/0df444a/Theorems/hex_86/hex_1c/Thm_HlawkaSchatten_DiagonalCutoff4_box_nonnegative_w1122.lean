-- Prove2me | Theorems.hex_86.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1122
-- name    : HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1122
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:08:57.661895+00:00
-- url     : https://prove2.me/theorems/861c128d-a56f-4dd6-8173-b5254eec3955
-- title:
--   Nonnegative Hlawka deficit in the certified coordinate box near exponent four
-- statement:
--   For the real exponent interval and the nine coordinate bounds stated formally, the sharp-constant Hlawka deficit is nonnegative. No normalization, sign-chart coverage, or universal localization is assumed beyond the displayed coordinate box. This is the local averaging step in the cutoff-four proof.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1122 (p : ℝ) (hpa : (4157/1024 : ℝ) ≤ p) (hpb : p ≤ (8315/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(62229/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59283/100000 : ℝ)
      else (79747/100000 : ℝ) ≤ X j i ∧ X j i ≤ (2077/2500 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by sorry
