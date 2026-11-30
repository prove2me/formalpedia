-- Prove2me | Theorems.hex_84.hex_db.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1023
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1023
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:17:58.086614+00:00
-- url     : https://prove2.me/theorems/84db0f69-039e-4855-9362-557cbb474f9f
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8215/2048 ≤ p ≤ 1027/256
-- statement:
--   For every real p in [8215/2048,1027/256], the campaign cyclic constant satisfies the Hlawka inequality for all triples in real dimension three. There are no localization or sign hypotheses.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1023 (p : ℝ) (hpa : (8215/2048 : ℝ) ≤ p) (hpb : p ≤ (1027/256 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
