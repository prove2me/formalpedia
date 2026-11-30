-- Prove2me | Theorems.hex_b5.hex_89.Thm_SoberonConvexBody_SphereGeometry_measurableSet_frameStrips
-- name    : SoberonConvexBody.SphereGeometry.measurableSet_frameStrips
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:03:23.587546+00:00
-- url     : https://prove2.me/theorems/b589d5ed-3833-5df1-a5c5-504095d3169f
-- title:
--   Sphere Geometry: measurable Set frame Strips
-- statement:
--   The Sphere Geometry construction uses the measurable Set frame Strips property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L120-L124
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L120-L124

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.measurableSet_frameStrips (q : Fin 4 -> V) (h : Real) :
    MeasurableSet (frameStrips q h) := by sorry
