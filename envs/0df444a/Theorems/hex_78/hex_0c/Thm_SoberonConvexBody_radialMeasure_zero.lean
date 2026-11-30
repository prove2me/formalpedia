-- Prove2me | Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
-- name    : SoberonConvexBody.radialMeasure_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:25.40256+00:00
-- url     : https://prove2.me/theorems/780cfb66-b020-5699-a61d-3781d61c3a8c
-- title:
--   Soberon Convex Body: radial Measure zero
-- statement:
--   The Soberon Convex Body construction uses the radial Measure zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L60-L62
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L60-L62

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

theorem SoberonConvexBody.radialMeasure_zero (tau : ℝ) :
    radialMeasure tau 0 = volume.restrict (Metric.closedBall (0 : E4) 1) := by sorry
