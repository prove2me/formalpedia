-- Prove2me | Theorems.hex_a3.hex_e2.Thm_Besicovitch_fourChildrenPacking_score_nonnegative
-- name    : Besicovitch.fourChildrenPacking_score_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:56:10.521537+00:00
-- url     : https://prove2.me/theorems/a3e25a57-0d4c-52d1-82d4-c20238dc2e04
-- title:
--   Besicovitch: four Children Packing score nonnegative
-- statement:
--   A split below `c(L+M)` gives the four-child packing nonnegative score at `c/2`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L295-L315
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L295-L315

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.fourChildrenPacking_score_nonnegative
    (configuration : SixPointConfiguration E) {c L M x y : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1)
    (hc : 0 < c)
    (hdiameter : fourChildrenSplitDiameter L M x y
      (dist (configuration .red .left) (configuration .blue .left))
      (dist (configuration .red .left) (configuration .blue .right))
      (dist (configuration .red .right) (configuration .blue .left))
      (dist (configuration .red .right) (configuration .blue .right)) ≤ c * (L + M)) :
    0 ≤ (fourChildrenPacking configuration hLdist hMdist hL hx_lower hx_upper hM
      hy_lower hy_upper).score (c / 2) := by sorry
