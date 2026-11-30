-- Prove2me | Theorems.hex_d5.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1255
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1255
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:18:07.667168+00:00
-- url     : https://prove2.me/theorems/d5c2399c-8994-4f4d-b90b-621c57107267
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8447/2048 ≤ p ≤ 33/8
-- statement:
--   For every real p in [8447/2048,33/8], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1255 (p : ℝ) (hpa : (8447/2048 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
