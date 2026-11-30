-- Prove2me | Theorems.hex_62.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1092
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1092
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:56:36.329093+00:00
-- url     : https://prove2.me/theorems/62ef568b-60a7-4804-9883-2ef63814ded1
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 2071/512 ≤ p ≤ 8285/2048
-- statement:
--   For every real p in [2071/512,8285/2048], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1092 (p : ℝ) (hpa : (2071/512 : ℝ) ≤ p) (hpb : p ≤ (8285/2048 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
