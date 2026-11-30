-- Prove2me | Theorems.hex_6d.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10086_s5
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10086_s5
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:39:19.172816+00:00
-- url     : https://prove2.me/theorems/6d618c86-439d-431d-95b7-334450dc35d8
-- title:
--   Hlawka collision chart 10087, bounded proof step 6
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10086_s5 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev4 : (0 : ℝ) ≤ ((99863/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(99863/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-99639/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-99639/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(48997/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(48997/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1243/1250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1243/1250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-49689/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-49689/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(97783/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(97783/100000 : ℝ)*X 1 2) := by sorry
