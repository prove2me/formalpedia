-- Prove2me | Theorems.hex_4f.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1071
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1071
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:47:02.832781+00:00
-- url     : https://prove2.me/theorems/4fc23175-7463-4768-a9f1-8b6d792ff548
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8263/2048 ≤ p ≤ 1033/256
-- statement:
--   For every real p in [8263/2048,1033/256], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1071 (p : ℝ) (hpa : (8263/2048 : ℝ) ≤ p) (hpb : p ≤ (1033/256 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
