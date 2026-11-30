-- Prove2me | Theorems.hex_d6.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10068_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10068_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:32:53.180711+00:00
-- url     : https://prove2.me/theorems/d6533605-f073-40c9-b1be-c346a612611c
-- title:
--   Hlawka collision chart 10069, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10068_s1 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, false, false]])
    (hprev0 : (0 : ℝ) ≤ ((4373/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4373/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-19049/25000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(-19049/25000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-59713/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-59713/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1229/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1229/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-32413/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(-32413/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-2297/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-2297/10000 : ℝ)*X 1 2) := by sorry
