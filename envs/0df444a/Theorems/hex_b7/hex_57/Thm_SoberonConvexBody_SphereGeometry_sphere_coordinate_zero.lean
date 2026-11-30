-- Prove2me | Theorems.hex_b7.hex_57.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinate_zero
-- name    : SoberonConvexBody.SphereGeometry.sphere_coordinate_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:44.208481+00:00
-- url     : https://prove2.me/theorems/b7573e19-30b2-5320-98a4-dcce8ffdc291
-- title:
--   Sphere Geometry: sphere coordinate zero
-- statement:
--   Intersections of coordinate hyperplanes with the sphere are null.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L124-L139
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L124-L139

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.sphere_coordinate_zero (i : Fin 4) :
    sphereVolume (setOf fun (u : UnitSphere) => (u : V) i = 0) = 0 := by sorry
