-- Prove2me | Theorems.hex_82.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10047_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10047_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:17:07.357901+00:00
-- url     : https://prove2.me/theorems/82c4a704-5858-4d4b-957e-7d2529dc5c53
-- title:
--   Hlawka collision chart 10048, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10047_s2 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((14733/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(14733/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-1817/3125 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-1817/3125 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44919/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(44919/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((7703/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(7703/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-7507/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-7507/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(27523/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(27523/50000 : ℝ)*X 1 2) := by sorry
