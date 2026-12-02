-- Prove2me | Theorems.hex_a8.hex_73.Thm_Besicovitch_blueRootEdgeRedTrianglePacking_virtualDiameter
-- name    : Besicovitch.blueRootEdgeRedTrianglePacking_virtualDiameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:27.442162+00:00
-- url     : https://prove2.me/theorems/a873f522-cb61-52d3-b51e-1afe6d1542b3
-- title:
--   Besicovitch: blue Root Edge Red Triangle Packing virtual Diameter
-- statement:
--   The virtual diameter of supports `73` and `75` is the root-edge split diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L579-L736
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L579-L736

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]

theorem Besicovitch.blueRootEdgeRedTrianglePacking_virtualDiameter
    (configuration : SixPointConfiguration E) (blueLabel : SixPointLabel)
    (hblueLabel : blueLabel ≠ .root) {R L x : ℝ}
    (hRdist : dist (configuration .blue .root) (configuration .blue blueLabel) = R)
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hR_one : R ≤ 1) (hL : 1 ≤ L) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueRootEdgeRedTrianglePacking configuration blueLabel hblueLabel hRdist hR_one hx_zero hx_R
      hredLeft hredRight).virtualDiameter =
      rootEdgeSplitDiameter R L x (blueRootRedTriangleReach configuration)
        (blueChildRedTriangleReach configuration blueLabel) := by sorry
