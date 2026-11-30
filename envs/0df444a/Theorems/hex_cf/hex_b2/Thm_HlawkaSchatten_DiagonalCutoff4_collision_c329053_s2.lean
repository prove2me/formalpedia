-- Prove2me | Theorems.hex_cf.hex_b2.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c329053_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c329053_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T01:03:32.672341+00:00
-- url     : https://prove2.me/theorems/cfb208ea-f737-40d3-b659-3102c1309114
-- title:
--   Hlawka collision chart 329054, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[93/16,95/16]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c329053_s2 (p : ℝ) (hpa : (93/16 : ℝ) ≤ p) (hpb : p ≤ (95/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (55589/25000 : ℝ) (160257/100000 : ℝ) (10347/12500 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((3333/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(3333/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(22207/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(22207/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(21759/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(21759/100000 : ℝ)*X 1 2)) : False := by sorry
