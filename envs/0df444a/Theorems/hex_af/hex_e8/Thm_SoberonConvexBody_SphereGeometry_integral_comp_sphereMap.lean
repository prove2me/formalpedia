-- Prove2me | Theorems.hex_af.hex_e8.Thm_SoberonConvexBody_SphereGeometry_integral_comp_sphereMap
-- name    : SoberonConvexBody.SphereGeometry.integral_comp_sphereMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:44.191053+00:00
-- url     : https://prove2.me/theorems/afe83da5-ebf8-5c96-9b13-5b4660d133a1
-- title:
--   Sphere Geometry: integral comp sphere Map
-- statement:
--   Change of variables for scalar sphere integrals.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L91-L95
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L91-L95

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.integral_comp_sphereMap (e : V ≃ₗᵢ[Real] V) (f : UnitSphere -> Real) :
    (∫ u, f (sphereMap e u) ∂ sphereVolume) =
      ∫ u, f u ∂ sphereVolume := by sorry
