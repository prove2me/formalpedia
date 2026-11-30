-- Prove2me | Theorems.hex_cb.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10080_s5
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10080_s5
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:36:25.721982+00:00
-- url     : https://prove2.me/theorems/cb132d46-e21e-4f6e-9c7e-2b9cd6a161c6
-- title:
--   Hlawka collision chart 10081, bounded proof step 6
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10080_s5 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]])
    (hprev4 : (0 : ℝ) ≤ ((28133/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(28133/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((268/3125 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(268/3125 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34153/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(34153/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((394/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(394/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((173/25000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(173/25000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(7707/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(7707/50000 : ℝ)*X 1 2) := by sorry
