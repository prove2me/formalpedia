-- Prove2me | Theorems.hex_76.hex_ce.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304086_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304086_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:37:43.061583+00:00
-- url     : https://prove2.me/theorems/76ce69a0-0d25-41a3-a53c-ccf31d0547bb
-- title:
--   Hlawka collision chart 304087, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[33/8,133/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304086_s2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((17147/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(17147/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-93473/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-93473/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(91621/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(91621/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((37107/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(37107/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-8753/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-8753/10000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85659/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85659/100000 : ℝ)*X 1 2) := by sorry
