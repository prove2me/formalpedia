-- Prove2me | Theorems.hex_90.hex_d3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10036_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10036_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:14:16.27399+00:00
-- url     : https://prove2.me/theorems/90d359a7-fd5b-43ca-81db-d452f158c6f6
-- title:
--   Hlawka collision chart 10037, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10036_s3 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]])
    (hprev2 : (0 : ℝ) ≤ ((3439/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(3439/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-26919/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-26919/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-53989/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-53989/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((4907/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4907/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-23179/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-23179/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-23191/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-23191/100000 : ℝ)*X 1 2) := by sorry
