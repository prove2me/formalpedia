-- Prove2me | Theorems.hex_9a.hex_9a.Thm_SoberonConvexBody_scaledObstruction_ne_zero
-- name    : SoberonConvexBody.scaledObstruction_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:04.309534+00:00
-- url     : https://prove2.me/theorems/9a9ab206-6621-5c57-97f3-aa5772cd5979
-- title:
--   Soberon Convex Body: scaled Obstruction ne zero
-- statement:
--   Scaling by the five proved-positive moments does not introduce zeros.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L349-L359
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L349-L359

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

theorem SoberonConvexBody.scaledObstruction_ne_zero
    {tau : Real} {q : Fin 4 -> E4}
    (h : Tensors.obstruction tau q ≠ 0) :
    scaledObstruction tau q ≠ 0 := by sorry
