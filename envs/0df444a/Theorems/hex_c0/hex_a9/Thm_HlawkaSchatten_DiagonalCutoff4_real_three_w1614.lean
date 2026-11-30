-- Prove2me | Theorems.hex_c0.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1614
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1614
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:04:39.507728+00:00
-- url     : https://prove2.me/theorems/c0a9fe8e-2c22-4563-a4d8-f1360e2b571f
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 4771/1024 ≤ p ≤ 4775/1024
-- statement:
--   For every real p in [4771/1024,4775/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1614 (p : ℝ) (hpa : (4771/1024 : ℝ) ≤ p) (hpb : p ≤ (4775/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
