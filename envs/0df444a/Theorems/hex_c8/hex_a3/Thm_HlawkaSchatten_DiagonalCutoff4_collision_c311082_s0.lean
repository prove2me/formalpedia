-- Prove2me | Theorems.hex_c8.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311082_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c311082_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:08:22.93623+00:00
-- url     : https://prove2.me/theorems/c8a30948-20d7-47e0-a30b-142bbb579192
-- title:
--   Hlawka collision chart 311083, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[71/16,9/2]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c311082_s0 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, true, true]]) : (0 : ℝ) ≤ ((18839/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(18839/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((86479/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(86479/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(78937/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(78937/100000 : ℝ)*X 1 2) := by sorry
