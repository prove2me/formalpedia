-- Prove2me | Theorems.hex_4e.hex_9f.Thm_SoberonConvexBody_direction_pos_smul_unitSphere
-- name    : SoberonConvexBody.direction_pos_smul_unitSphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:09.120271+00:00
-- url     : https://prove2.me/theorems/4e9f4746-cf7a-536c-ae73-07ba6bec739a
-- title:
--   Soberon Convex Body: direction pos smul unit Sphere
-- statement:
--   Positive radial scaling does not change the unit direction.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L368-L374
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L368-L374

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

theorem SoberonConvexBody.direction_pos_smul_unitSphere
    (u : Metric.sphere (0 : E4) 1) (r : Set.Ioi (0 : ℝ)) :
    direction ((r : ℝ) • (u : E4)) = (u : E4) := by sorry
