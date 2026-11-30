-- Prove2me | Theorems.hex_c7.hex_0f.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1003
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1003
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:16:30.909794+00:00
-- url     : https://prove2.me/theorems/c70fbf19-818c-44a2-bb43-1c2443e4eae8
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8195/2048 ≤ p ≤ 2049/512
-- statement:
--   For every real p in [8195/2048,2049/512], the campaign cyclic constant satisfies the Hlawka inequality for all triples in real dimension three. There are no localization or sign hypotheses.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1003 (p : ℝ) (hpa : (8195/2048 : ℝ) ≤ p) (hpb : p ≤ (2049/512 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
