-- Prove2me | Theorems.hex_7e.hex_aa.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304063_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304063_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:35:56.982149+00:00
-- url     : https://prove2.me/theorems/7eaaa902-3528-440e-b5c5-2eb4a0ca65ce
-- title:
--   Hlawka collision chart 304064, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[33/8,133/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304063_s2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((91711/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(91711/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(18257/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(18257/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(22209/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(22209/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((10769/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10769/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(86079/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(86079/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(41617/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(41617/50000 : ℝ)*X 1 2) := by sorry
