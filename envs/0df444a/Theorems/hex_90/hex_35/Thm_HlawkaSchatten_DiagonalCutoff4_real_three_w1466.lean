-- Prove2me | Theorems.hex_90.hex_35.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1466
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1466
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:46:10.738994+00:00
-- url     : https://prove2.me/theorems/90354d57-2297-4f33-ae6b-c076f8a147b0
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 4427/1024 ≤ p ≤ 4429/1024
-- statement:
--   For every real p in [4427/1024,4429/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1466 (p : ℝ) (hpa : (4427/1024 : ℝ) ≤ p) (hpb : p ≤ (4429/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
