-- Prove2me | Theorems.hex_78.hex_24.Thm_SoberonConvexBody_SphereGeometry_measurableSet_coordinateBox
-- name    : SoberonConvexBody.SphereGeometry.measurableSet_coordinateBox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:03:09.998303+00:00
-- url     : https://prove2.me/theorems/782430cf-d208-56c3-a9c5-3ef64935a090
-- title:
--   Sphere Geometry: measurable Set coordinate Box
-- statement:
--   The Sphere Geometry construction uses the measurable Set coordinate Box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L21-L27
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L21-L27

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.measurableSet_coordinateBox (i : Fin 4) (h : Real) :
    MeasurableSet (coordinateBox i h) := by sorry
