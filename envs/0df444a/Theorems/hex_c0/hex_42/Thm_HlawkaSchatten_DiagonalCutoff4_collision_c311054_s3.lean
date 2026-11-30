-- Prove2me | Theorems.hex_c0.hex_42.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311054_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c311054_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:06:53.586026+00:00
-- url     : https://prove2.me/theorems/c0427601-aa3a-4f52-91f2-b9b30f161332
-- title:
--   Hlawka collision chart 311055, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[71/16,9/2]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c311054_s3 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev2 : (0 : ℝ) ≤ ((43357/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(43357/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5691/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5691/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-31423/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-31423/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((5573/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5573/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1179/5000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(1179/5000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-14653/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-14653/100000 : ℝ)*X 1 2) := by sorry
