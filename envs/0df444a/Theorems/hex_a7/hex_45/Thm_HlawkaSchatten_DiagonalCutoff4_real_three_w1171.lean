-- Prove2me | Theorems.hex_a7.hex_45.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1171
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1171
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:44:32.278778+00:00
-- url     : https://prove2.me/theorems/a74536f7-3f60-4ece-98cd-1ba35ed25a71
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8363/2048 ≤ p ≤ 2091/512
-- statement:
--   For every real p in [8363/2048,2091/512], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1171 (p : ℝ) (hpa : (8363/2048 : ℝ) ≤ p) (hpb : p ≤ (2091/512 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
