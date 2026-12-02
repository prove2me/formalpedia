-- Prove2me | Theorems.hex_92.hex_80.Thm_Besicovitch_midpoint_crossDistance_le
-- name    : Besicovitch.midpoint_crossDistance_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:42.120742+00:00
-- url     : https://prove2.me/theorems/9280f8c7-0e69-5845-b10d-5bc9ffb199b4
-- title:
--   Besicovitch: midpoint cross Distance le
-- statement:
--   Midpoint convexity splits a cross distance into one term for each color.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L1076-L1090
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L1076-L1090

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

theorem Besicovitch.midpoint_crossDistance_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e p w : E) :
    ‖e - p - w‖ ≤ (‖e - (2 : ℝ) • p‖ + ‖e - (2 : ℝ) • w‖) / 2 := by sorry
