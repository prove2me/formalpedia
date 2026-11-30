-- Prove2me | Theorems.hex_d5.hex_51.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1192
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1192
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:55:07.315784+00:00
-- url     : https://prove2.me/theorems/d551f2e7-995d-48f3-8cf4-2a506baed551
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 131/32 ≤ p ≤ 8385/2048
-- statement:
--   For every real p in [131/32,8385/2048], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1192 (p : ℝ) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (8385/2048 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
