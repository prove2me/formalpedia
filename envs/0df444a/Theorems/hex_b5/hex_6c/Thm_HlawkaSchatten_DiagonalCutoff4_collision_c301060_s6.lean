-- Prove2me | Theorems.hex_b5.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301060_s6
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c301060_s6
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:39:01.596978+00:00
-- url     : https://prove2.me/theorems/b56c26ec-b25e-4705-a8e2-b9c9ea860ea1
-- title:
--   Hlawka collision chart 301061, bounded proof step 7
-- statement:
--   For the normalized ordered chart on $[129/32,65/16]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c301060_s6 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, false]])
    (hprev5 : (0 : ℝ) ≤ ((6787/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6787/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(58213/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(58213/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-10371/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-10371/25000 : ℝ)*X 1 2)) : False := by sorry
