-- Prove2me | Theorems.hex_b3.hex_2b.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1133
-- name    : HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1133
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:27:06.024443+00:00
-- url     : https://prove2.me/theorems/b32b776a-2dda-4cb0-a352-6d68042e0130
-- title:
--   Nonnegative Hlawka deficit in the certified coordinate box near exponent four
-- statement:
--   For the real exponent interval and the nine coordinate bounds stated formally, the sharp-constant Hlawka deficit is nonnegative. No normalization, sign-chart coverage, or universal localization is assumed beyond the displayed coordinate box. This is the local averaging step in the cutoff-four proof.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1133 (p : ℝ) (hpa : (8325/2048 : ℝ) ≤ p) (hpb : p ≤ (4163/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(6223/10000 : ℝ) ≤ X j i ∧ X j i ≤ -(14823/25000 : ℝ)
      else (79781/100000 : ℝ) ≤ X j i ∧ X j i ≤ (2597/3125 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by sorry
