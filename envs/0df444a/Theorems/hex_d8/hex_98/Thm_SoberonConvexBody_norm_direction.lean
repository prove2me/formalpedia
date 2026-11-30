-- Prove2me | Theorems.hex_d8.hex_98.Thm_SoberonConvexBody_norm_direction
-- name    : SoberonConvexBody.norm_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:34.716176+00:00
-- url     : https://prove2.me/theorems/d898f6de-6a85-56bd-8198-4510145ed6d8
-- title:
--   Soberon Convex Body: norm direction
-- statement:
--   Unit direction of a nonzero vector.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L168-L170
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L168-L170

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.norm_direction {x : E4} (hx : x ≠ 0) : ‖direction x‖ = 1 := by sorry
