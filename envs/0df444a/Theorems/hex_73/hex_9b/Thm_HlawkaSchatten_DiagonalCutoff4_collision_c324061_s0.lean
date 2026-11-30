-- Prove2me | Theorems.hex_73.hex_9b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c324061_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c324061_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:48:59.941171+00:00
-- url     : https://prove2.me/theorems/739b5efd-78a8-47f6-8930-83b03f528749
-- title:
--   Hlawka collision chart 324062, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[21/4,85/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c324061_s0 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (49571/25000 : ℝ) (83049/50000 : ℝ) (81117/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]]) : (0 : ℝ) ≤ ((3443/5000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(3443/5000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(68163/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(68163/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(63387/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(63387/100000 : ℝ)*X 1 2) := by sorry
