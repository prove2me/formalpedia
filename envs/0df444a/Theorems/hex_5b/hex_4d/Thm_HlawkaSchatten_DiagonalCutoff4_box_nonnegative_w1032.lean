-- Prove2me | Theorems.hex_5b.hex_4d.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1032
-- name    : HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1032
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:40:00.076084+00:00
-- url     : https://prove2.me/theorems/5b4dfb52-3248-4cd2-92e4-bbab8c60abdf
-- title:
--   Nonnegative Hlawka deficit in the certified coordinate box near exponent four
-- statement:
--   For the real exponent interval and the nine coordinate bounds stated formally, the sharp-constant Hlawka deficit is nonnegative. No normalization, sign-chart coverage, or universal localization is assumed beyond the displayed coordinate box. This is the local averaging step in the cutoff-four proof.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1032 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(3701/6250 : ℝ)
      else (9933/12500 : ℝ) ≤ X j i ∧ X j i ≤ (41437/50000 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by sorry
