-- Prove2me | Theorems.hex_60.hex_1f.Thm_Besicovitch_redSiblingBlueTrianglePacking_virtualDiameter
-- name    : Besicovitch.redSiblingBlueTrianglePacking_virtualDiameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:04.930003+00:00
-- url     : https://prove2.me/theorems/601f7970-4882-511d-b07e-bc5130ba33c3
-- title:
--   Besicovitch: red Sibling Blue Triangle Packing virtual Diameter
-- statement:
--   The virtual diameter of support `67` is its explicit one-dimensional diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L308-L465
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L308-L465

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

theorem Besicovitch.redSiblingBlueTrianglePacking_virtualDiameter
    (configuration : SixPointConfiguration E) {L M x : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    (redSiblingBlueTrianglePacking configuration hLdist hL hx_lower hx_upper hblueLeft
      hblueRight).virtualDiameter =
      siblingTriangleSplitDiameter L M x
        (redSiblingBlueTriangleReach configuration .left)
        (redSiblingBlueTriangleReach configuration .right) := by sorry
