-- Prove2me | Theorems.hex_d1.hex_93.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c312086_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c312086_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:24:28.76699+00:00
-- url     : https://prove2.me/theorems/d1930ed0-26df-424a-8a0d-8946c3740638
-- title:
--   Hlawka collision chart 312087, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[9/2,73/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c312086_s0 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]]) : (0 : ℝ) ≤ ((75889/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(75889/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-42711/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-42711/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85183/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85183/100000 : ℝ)*X 1 2) := by sorry
