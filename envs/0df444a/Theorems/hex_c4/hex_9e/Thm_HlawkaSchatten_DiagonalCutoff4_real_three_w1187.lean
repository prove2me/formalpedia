-- Prove2me | Theorems.hex_c4.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1187
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1187
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:49:56.024084+00:00
-- url     : https://prove2.me/theorems/c49e846d-978a-40da-a1d3-cdf4f0f170e0
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8379/2048 ≤ p ≤ 2095/512
-- statement:
--   For every real p in [8379/2048,2095/512], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1187 (p : ℝ) (hpa : (8379/2048 : ℝ) ≤ p) (hpb : p ≤ (2095/512 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
