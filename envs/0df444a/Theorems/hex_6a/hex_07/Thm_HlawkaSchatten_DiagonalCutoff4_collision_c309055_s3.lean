-- Prove2me | Theorems.hex_6a.hex_07.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c309055_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c309055_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:41:14.732567+00:00
-- url     : https://prove2.me/theorems/6a07b6e5-a483-4130-bad2-d2edbb359088
-- title:
--   Hlawka collision chart 309056, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[69/16,35/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c309055_s3 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((6869/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6869/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(67259/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(67259/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34371/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(34371/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((51173/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(51173/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51859/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51859/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3297/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3297/6250 : ℝ)*X 1 2) := by sorry
