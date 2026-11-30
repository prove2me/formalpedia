-- Prove2me | Theorems.hex_da.hex_7b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c326063_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c326063_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:55:44.202309+00:00
-- url     : https://prove2.me/theorems/da7b858f-38b7-4781-b3a6-a393bcc1638a
-- title:
--   Hlawka collision chart 326064, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[87/16,89/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c326063_s1 (p : ℝ) (hpa : (87/16 : ℝ) ≤ p) (hpb : p ≤ (89/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41253/20000 : ℝ) (163929/100000 : ℝ) (10213/12500 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((16459/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16459/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(65673/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(65673/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(6343/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(6343/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((39757/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(39757/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(20231/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(20231/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38693/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(38693/100000 : ℝ)*X 1 2) := by sorry
