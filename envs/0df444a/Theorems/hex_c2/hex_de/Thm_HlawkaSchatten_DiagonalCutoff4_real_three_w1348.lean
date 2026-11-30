-- Prove2me | Theorems.hex_c2.hex_de.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1348
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1348
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:57:55.727116+00:00
-- url     : https://prove2.me/theorems/c2def1a1-f064-4c85-a668-9df308c43575
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 4307/1024 ≤ p ≤ 1077/256
-- statement:
--   For every real p in [4307/1024,1077/256], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1348 (p : ℝ) (hpa : (4307/1024 : ℝ) ≤ p) (hpb : p ≤ (1077/256 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
