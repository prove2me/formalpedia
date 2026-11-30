-- Prove2me | Theorems.hex_d2.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10045_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10045_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:16:37.908494+00:00
-- url     : https://prove2.me/theorems/d26c68d0-f698-4b23-a96a-1d3e32a26777
-- title:
--   Hlawka collision chart 10046, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10045_s2 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((20391/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(20391/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-78317/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-78317/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(95909/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(95909/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((57531/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(57531/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-8799/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-8799/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(86227/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(86227/100000 : ℝ)*X 1 2) := by sorry
