-- Prove2me | Theorems.hex_7e.hex_74.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301048_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c301048_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:27:23.243842+00:00
-- url     : https://prove2.me/theorems/7e74451a-cd7c-4f29-b95b-332be5b66bde
-- title:
--   Hlawka collision chart 301049, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[129/32,65/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c301048_s2 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]])
    (hprev1 : (0 : ℝ) ≤ ((13321/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13321/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(66551/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(66551/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-3427/25000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-3427/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((15651/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15651/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(31297/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(31297/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-3373/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-3373/100000 : ℝ)*X 1 2) := by sorry
