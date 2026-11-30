-- Prove2me | Theorems.hex_52.hex_26.Thm_SoberonConvexBody_radialSet_zero
-- name    : SoberonConvexBody.radialSet_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:28.622133+00:00
-- url     : https://prove2.me/theorems/522699e5-0c7e-4a48-a587-b4b7d28a3130
-- title:
--   Soberon Convex Body: radial Set zero
-- statement:
--   At `eps = 0` the radial body is exactly the Euclidean unit ball.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L53-L58
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L53-L58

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

theorem SoberonConvexBody.radialSet_zero (tau : ℝ) :
    radialSet tau 0 = Metric.closedBall (0 : E4) 1 := by sorry
