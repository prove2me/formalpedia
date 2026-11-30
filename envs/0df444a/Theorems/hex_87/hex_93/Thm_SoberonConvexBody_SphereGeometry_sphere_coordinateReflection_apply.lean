-- Prove2me | Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
-- name    : SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:44.532345+00:00
-- url     : https://prove2.me/theorems/8793a2da-2c5b-50ea-a5f8-5c5f146d6558
-- title:
--   Sphere Geometry: sphere coordinate Reflection apply
-- statement:
--   The Sphere Geometry construction uses the sphere coordinate Reflection apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L264-L267
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L264-L267

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
    (i j : Fin 4) (u : UnitSphere) :
    (sphereMap (coordinateReflection i) u : V) j =
      if j = i then -(u : V) j else (u : V) j := by sorry

attribute [defeq] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
