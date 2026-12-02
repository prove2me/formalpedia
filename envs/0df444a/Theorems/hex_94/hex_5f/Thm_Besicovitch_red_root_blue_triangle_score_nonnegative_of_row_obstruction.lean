-- Prove2me | Theorems.hex_94.hex_5f.Thm_Besicovitch_red_root_blue_triangle_score_nonnegative_of_row_obstruction
-- name    : Besicovitch.red_root_blue_triangle_score_nonnegative_of_row_obstruction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:22.609691+00:00
-- url     : https://prove2.me/theorems/945f4149-844a-5336-98fc-f7d569a5010e
-- title:
--   Besicovitch: red root blue triangle score nonnegative of row obstruction
-- statement:
--   A row obstruction makes support `17` a nonnegative-score endpoint packing.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RowColumnRescue.lean#L1211-L1226
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RowColumnRescue.lean#L1211-L1226

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_f8.hex_4f.Def_Besicovitch_SixPoint_RowColumnRescue
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]

theorem Besicovitch.red_root_blue_triangle_score_nonnegative_of_row_obstruction [InnerProductSpace ℝ E]
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS)
    (redLabel : SixPointLabel) (hredLabel : redLabel ≠ .root)
    (hrow :
      2 + 2 * (barC - 1) *
          dist (configuration .red .left) (configuration .red .right) +
          (2 * barC - 1) *
            dist (configuration .blue .left) (configuration .blue .right) ≤
        dist (configuration .red redLabel) (configuration .blue .left) +
          dist (configuration .red redLabel) (configuration .blue .right)) :
    0 ≤ (redRootBlueTrianglePacking configuration
      (h.child_distance .blue .left (by simp))
      (h.child_distance .blue .right (by simp))).score barS := by sorry
