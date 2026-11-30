-- Prove2me | Theorems.hex_be.hex_b0.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301054_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c301054_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:31:17.816286+00:00
-- url     : https://prove2.me/theorems/beb0bae7-549e-480b-9f4d-974815deceba
-- title:
--   Hlawka collision chart 301055, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[129/32,65/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c301054_s3 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev2 : (0 : ℝ) ≤ ((38977/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(38977/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(40981/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(40981/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-81/125 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-81/125 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((64959/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(64959/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(68271/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(68271/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-10543/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-10543/20000 : ℝ)*X 1 2) := by sorry
