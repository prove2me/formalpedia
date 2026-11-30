-- Prove2me | Theorems.hex_77.hex_af.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c309086_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c309086_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:43:50.773008+00:00
-- url     : https://prove2.me/theorems/77af0bc2-3c29-43b1-bf8c-e8b92843d278
-- title:
--   Hlawka collision chart 309087, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[69/16,35/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c309086_s1 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((84249/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(84249/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-45671/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-45671/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(90557/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(90557/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((63741/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(63741/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-15951/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-15951/20000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(39463/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(39463/50000 : ℝ)*X 1 2) := by sorry
