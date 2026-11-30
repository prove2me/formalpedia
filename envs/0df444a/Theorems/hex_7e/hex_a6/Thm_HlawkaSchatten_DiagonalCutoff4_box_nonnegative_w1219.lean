-- Prove2me | Theorems.hex_7e.hex_a6.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1219
-- name    : HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1219
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:04:37.246817+00:00
-- url     : https://prove2.me/theorems/7ea6b99b-ce00-4dd0-8b89-296fd38f1e18
-- title:
--   Nonnegative Hlawka deficit in the certified coordinate box near exponent four
-- statement:
--   For the real exponent interval and the nine coordinate bounds stated formally, the sharp-constant Hlawka deficit is nonnegative. No normalization, sign-chart coverage, or universal localization is assumed beyond the displayed coordinate box. This is the local averaging step in the cutoff-four proof.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1219 (p : ℝ) (hpa : (8411/2048 : ℝ) ≤ p) (hpb : p ≤ (2103/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(31121/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(59359/100000 : ℝ)
      else (80041/100000 : ℝ) ≤ X j i ∧ X j i ≤ (16659/20000 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by sorry
