-- Prove2me | Theorems.hex_8a.hex_90.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301045_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c301045_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:25:54.547011+00:00
-- url     : https://prove2.me/theorems/8a9051f2-9879-4a0b-961b-1917562ddc02
-- title:
--   Hlawka collision chart 301046, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[129/32,65/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c301045_s1 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((727/800 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(727/800 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-83911/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-83911/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(48183/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(48183/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((63451/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(63451/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-35371/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-35371/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2746/3125 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2746/3125 : ℝ)*X 1 2) := by sorry
