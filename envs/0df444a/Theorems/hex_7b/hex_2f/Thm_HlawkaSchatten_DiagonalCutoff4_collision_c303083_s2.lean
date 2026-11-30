-- Prove2me | Theorems.hex_7b.hex_2f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303083_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c303083_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:54:59.545209+00:00
-- url     : https://prove2.me/theorems/7b2fe2f6-c8cc-400f-bde4-3e3d58756a13
-- title:
--   Hlawka collision chart 303084, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[131/32,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c303083_s2 (p : ℝ) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7521/5000 : ℝ) (91389/50000 : ℝ) (76461/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((64317/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(64317/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((67581/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(67581/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(36733/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(36733/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((4661/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4661/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((39379/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(39379/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(20629/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(20629/50000 : ℝ)*X 1 2) := by sorry
