-- Prove2me | Theorems.hex_cd.hex_25.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1721
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1721
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:49:42.719559+00:00
-- url     : https://prove2.me/theorems/cd258e5d-c98e-4da0-815b-204b8bbbcd08
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 5383/1024 ≤ p ≤ 5391/1024
-- statement:
--   For every real p in [5383/1024,5391/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1721 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
