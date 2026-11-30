-- Prove2me | Theorems.hex_b5.hex_70.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1025
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1025
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:15:34.701766+00:00
-- url     : https://prove2.me/theorems/b570e243-e974-428c-9bd6-d4126680bc0c
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8217/2048 ≤ p ≤ 4109/1024
-- statement:
--   For every real p in [8217/2048,4109/1024], the campaign cyclic constant satisfies the Hlawka inequality for all triples in real dimension three. There are no localization or sign hypotheses.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1025 (p : ℝ) (hpa : (8217/2048 : ℝ) ≤ p) (hpb : p ≤ (4109/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
