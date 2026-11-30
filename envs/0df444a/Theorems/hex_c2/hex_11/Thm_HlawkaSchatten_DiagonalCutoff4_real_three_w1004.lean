-- Prove2me | Theorems.hex_c2.hex_11.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1004
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1004
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:16:29.444985+00:00
-- url     : https://prove2.me/theorems/c211233b-c980-484d-8e07-964806e7d311
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 2049/512 ≤ p ≤ 8197/2048
-- statement:
--   For every real p in [2049/512,8197/2048], the campaign cyclic constant satisfies the Hlawka inequality for all triples in real dimension three. There are no localization or sign hypotheses.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1004 (p : ℝ) (hpa : (2049/512 : ℝ) ≤ p) (hpb : p ≤ (8197/2048 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
