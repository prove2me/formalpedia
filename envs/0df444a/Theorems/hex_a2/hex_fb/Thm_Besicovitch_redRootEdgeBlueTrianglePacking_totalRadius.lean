-- Prove2me | Theorems.hex_a2.hex_fb.Thm_Besicovitch_redRootEdgeBlueTrianglePacking_totalRadius
-- name    : Besicovitch.redRootEdgeBlueTrianglePacking_totalRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:20.055472+00:00
-- url     : https://prove2.me/theorems/a2fb647a-1a49-50bc-b7d2-674f82eed9e4
-- title:
--   Besicovitch: red Root Edge Blue Triangle Packing total Radius
-- statement:
--   The total radius of a red root-edge packing is its edge length plus a semiperimeter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L249-L282
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L249-L282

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

theorem Besicovitch.redRootEdgeBlueTrianglePacking_totalRadius
    (configuration : SixPointConfiguration E) (redLabel : SixPointLabel)
    (hredLabel : redLabel ≠ .root) {R x : ℝ}
    (hRdist : dist (configuration .red .root) (configuration .red redLabel) = R)
    (hR_one : R ≤ 1) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    (redRootEdgeBlueTrianglePacking configuration redLabel hredLabel hRdist hR_one hx_zero hx_R
      hblueLeft hblueRight).totalRadius = R +
      (dist (configuration .blue .root) (configuration .blue .left) +
        dist (configuration .blue .root) (configuration .blue .right) +
          dist (configuration .blue .left) (configuration .blue .right)) / 2 := by sorry
