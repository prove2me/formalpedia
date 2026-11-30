-- Prove2me | Theorems.hex_7e.hex_55.Thm_SoberonConvexBody_SphereGeometry_coordinateMoment_pos
-- name    : SoberonConvexBody.SphereGeometry.coordinateMoment_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:27.664336+00:00
-- url     : https://prove2.me/theorems/7e559c63-ce12-5540-86a9-53e436983db2
-- title:
--   Sphere Geometry: coordinate Moment pos
-- statement:
--   Coordinate moments are strictly positive, including all four cubic
--   moments and the quartic moment needed for the high characters.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L195-L209
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L195-L209

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.coordinateMoment_pos (I : Finset (Fin 4)) :
    0 < coordinateMoment I := by sorry
