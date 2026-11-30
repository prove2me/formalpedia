-- Prove2me | Theorems.hex_c1.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c307057_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c307057_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:02:00.759658+00:00
-- url     : https://prove2.me/theorems/c1560d52-b85f-4a05-a42a-2d31d7c02c91
-- title:
--   Hlawka collision chart 307058, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[135/32,17/4]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c307057_s2 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19431/12500 : ℝ) (92559/50000 : ℝ) (4817/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((20873/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(20873/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(83297/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(83297/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(36299/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(36299/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((69361/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(69361/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(69331/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(69331/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(3021/20000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(3021/20000 : ℝ)*X 1 2) := by sorry
