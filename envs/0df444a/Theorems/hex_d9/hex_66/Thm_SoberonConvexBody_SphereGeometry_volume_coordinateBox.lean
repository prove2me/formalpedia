-- Prove2me | Theorems.hex_d9.hex_66.Thm_SoberonConvexBody_SphereGeometry_volume_coordinateBox
-- name    : SoberonConvexBody.SphereGeometry.volume_coordinateBox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:02:54.900651+00:00
-- url     : https://prove2.me/theorems/d96675c9-feab-540d-8c48-8176b1aff637
-- title:
--   Sphere Geometry: volume coordinate Box
-- statement:
--   Exact Euclidean volume of the coordinate box.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L30-L71
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L30-L71

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.volume_coordinateBox (i : Fin 4) (h : Real) (hh : 0 ≤ h) :
    (volume : Measure V) (coordinateBox i h) = ENNReal.ofReal (16 * h) := by sorry
