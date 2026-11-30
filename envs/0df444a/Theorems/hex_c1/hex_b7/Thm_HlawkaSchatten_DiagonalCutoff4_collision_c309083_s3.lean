-- Prove2me | Theorems.hex_c1.hex_b7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c309083_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c309083_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:43:45.720987+00:00
-- url     : https://prove2.me/theorems/c1b7a14e-4e1c-4e72-8ded-6bed6cc4a726
-- title:
--   Hlawka collision chart 309084, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[69/16,35/8]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c309083_s3 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((859/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(859/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((29973/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(29973/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1509/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1509/5000 : ℝ)*X 1 2)) : False := by sorry
