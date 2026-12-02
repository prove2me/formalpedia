-- Prove2me | Theorems.hex_83.hex_34.Thm_Besicovitch_redSiblingBlueTrianglePacking_totalRadius
-- name    : Besicovitch.redSiblingBlueTrianglePacking_totalRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:06.11859+00:00
-- url     : https://prove2.me/theorems/83343876-f3ee-5999-9900-a69f30103694
-- title:
--   Besicovitch: red Sibling Blue Triangle Packing total Radius
-- statement:
--   The total radius of support `67` is the sibling length plus blue semiperimeter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L136-L165
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L136-L165

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.redSiblingBlueTrianglePacking_totalRadius
    (configuration : SixPointConfiguration E) {L x : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    (redSiblingBlueTrianglePacking configuration hLdist hL hx_lower hx_upper hblueLeft
      hblueRight).totalRadius = L +
      (dist (configuration .blue .root) (configuration .blue .left) +
        dist (configuration .blue .root) (configuration .blue .right) +
        dist (configuration .blue .left) (configuration .blue .right)) / 2 := by sorry
