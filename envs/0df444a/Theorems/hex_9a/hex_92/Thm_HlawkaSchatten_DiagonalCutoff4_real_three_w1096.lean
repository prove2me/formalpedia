-- Prove2me | Theorems.hex_9a.hex_92.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1096
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1096
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:58:16.820986+00:00
-- url     : https://prove2.me/theorems/9a92da48-58fc-4f3d-ab5c-7454fce44632
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 259/64 ≤ p ≤ 8289/2048
-- statement:
--   For every real p in [259/64,8289/2048], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1096 (p : ℝ) (hpa : (259/64 : ℝ) ≤ p) (hpb : p ≤ (8289/2048 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
