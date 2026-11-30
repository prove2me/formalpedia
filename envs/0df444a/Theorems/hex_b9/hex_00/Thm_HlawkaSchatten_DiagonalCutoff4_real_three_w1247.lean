-- Prove2me | Theorems.hex_b9.hex_00.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1247
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1247
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:15:01.404459+00:00
-- url     : https://prove2.me/theorems/b9008a26-828c-4167-9212-da50f8ec262c
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8439/2048 ≤ p ≤ 1055/256
-- statement:
--   For every real p in [8439/2048,1055/256], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1247 (p : ℝ) (hpa : (8439/2048 : ℝ) ≤ p) (hpb : p ≤ (1055/256 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
