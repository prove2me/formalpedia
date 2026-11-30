-- Prove2me | Theorems.hex_4b.hex_31.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1012
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1012
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:16:58.656424+00:00
-- url     : https://prove2.me/theorems/4b3185b6-9378-4475-add8-7dd47c38b76d
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 2051/512 ≤ p ≤ 8205/2048
-- statement:
--   For every real p in [2051/512,8205/2048], the campaign cyclic constant satisfies the Hlawka inequality for all triples in real dimension three. There are no localization or sign hypotheses.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1012 (p : ℝ) (hpa : (2051/512 : ℝ) ≤ p) (hpb : p ≤ (8205/2048 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
