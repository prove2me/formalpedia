-- Prove2me | Theorems.hex_56.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1227
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1227
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:07:19.316624+00:00
-- url     : https://prove2.me/theorems/56a12ada-4018-4b50-98da-b9cdab3af453
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8419/2048 ≤ p ≤ 2105/512
-- statement:
--   For every real p in [8419/2048,2105/512], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1227 (p : ℝ) (hpa : (8419/2048 : ℝ) ≤ p) (hpb : p ≤ (2105/512 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
