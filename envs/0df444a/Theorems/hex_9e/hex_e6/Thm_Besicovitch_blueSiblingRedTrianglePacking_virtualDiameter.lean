-- Prove2me | Theorems.hex_9e.hex_e6.Thm_Besicovitch_blueSiblingRedTrianglePacking_virtualDiameter
-- name    : Besicovitch.blueSiblingRedTrianglePacking_virtualDiameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:13.392504+00:00
-- url     : https://prove2.me/theorems/9ee69995-4a95-56a7-aa26-2ed65c30d480
-- title:
--   Besicovitch: blue Sibling Red Triangle Packing virtual Diameter
-- statement:
--   The virtual diameter of support `76` is its explicit one-dimensional diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L468-L623
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L468-L623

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

theorem Besicovitch.blueSiblingRedTrianglePacking_virtualDiameter
    (configuration : SixPointConfiguration E) {L M y : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueSiblingRedTrianglePacking configuration hMdist hM hy_lower hy_upper hredLeft
      hredRight).virtualDiameter =
      siblingTriangleSplitDiameter M L y
        (blueSiblingRedTriangleReach configuration .left)
        (blueSiblingRedTriangleReach configuration .right) := by sorry
