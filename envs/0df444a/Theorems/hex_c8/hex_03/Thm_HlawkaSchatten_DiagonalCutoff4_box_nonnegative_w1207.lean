-- Prove2me | Theorems.hex_c8.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1207
-- name    : HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1207
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:00:16.096753+00:00
-- url     : https://prove2.me/theorems/c803fd90-13aa-4cad-b042-fb13d63f40df
-- title:
--   Nonnegative Hlawka deficit in the certified coordinate box near exponent four
-- statement:
--   For the real exponent interval and the nine coordinate bounds stated formally, the sharp-constant Hlawka deficit is nonnegative. No normalization, sign-chart coverage, or universal localization is assumed beyond the displayed coordinate box. This is the local averaging step in the cutoff-four proof.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1207 (p : ℝ) (hpa : (8399/2048 : ℝ) ≤ p) (hpb : p ≤ (525/128 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(389/625 : ℝ) ≤ X j i ∧ X j i ≤ -(59349/100000 : ℝ)
      else (16001/20000 : ℝ) ≤ X j i ∧ X j i ≤ (83269/100000 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by sorry
