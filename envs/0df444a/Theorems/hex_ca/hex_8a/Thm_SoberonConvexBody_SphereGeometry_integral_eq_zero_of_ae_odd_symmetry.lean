-- Prove2me | Theorems.hex_ca.hex_8a.Thm_SoberonConvexBody_SphereGeometry_integral_eq_zero_of_ae_odd_symmetry
-- name    : SoberonConvexBody.SphereGeometry.integral_eq_zero_of_ae_odd_symmetry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:59:13.097511+00:00
-- url     : https://prove2.me/theorems/ca8abcf8-3975-4f2d-988d-81d4417389c9
-- title:
--   Sphere Geometry: integral eq zero of ae odd symmetry
-- statement:
--   Almost-everywhere version, suitable for sign functions whose convention
--   at zero breaks pointwise oddness on a null section.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L224-L231
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L224-L231

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.integral_eq_zero_of_ae_odd_symmetry
    (e : V ≃ₗᵢ[Real] V) (f : UnitSphere -> Real)
    (h : ∀ᵐ u ∂ sphereVolume, f (sphereMap e u) = -f u) :
    (∫ u, f u ∂ sphereVolume) = 0 := by sorry
