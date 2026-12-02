-- Prove2me | Theorems.hex_8a.hex_f6.Thm_Besicovitch_blue_root_red_triangle_score_nonnegative_of_column_obstruction
-- name    : Besicovitch.blue_root_red_triangle_score_nonnegative_of_column_obstruction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:22.478511+00:00
-- url     : https://prove2.me/theorems/8af63bd4-21cb-5046-953c-b4e95d3dba9e
-- title:
--   Besicovitch: blue root red triangle score nonnegative of column obstruction
-- statement:
--   A column obstruction makes support `71` a nonnegative-score endpoint packing.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RowColumnRescue.lean#L1229-L1244
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RowColumnRescue.lean#L1229-L1244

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

theorem Besicovitch.blue_root_red_triangle_score_nonnegative_of_column_obstruction [InnerProductSpace ℝ E]
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS)
    (blueLabel : SixPointLabel) (hblueLabel : blueLabel ≠ .root)
    (hcolumn :
      2 + 2 * (barC - 1) *
          dist (configuration .blue .left) (configuration .blue .right) +
          (2 * barC - 1) *
            dist (configuration .red .left) (configuration .red .right) ≤
        dist (configuration .red .left) (configuration .blue blueLabel) +
          dist (configuration .red .right) (configuration .blue blueLabel)) :
    0 ≤ (blueRootRedTrianglePacking configuration
      (h.child_distance .red .left (by simp))
      (h.child_distance .red .right (by simp))).score barS := by sorry
