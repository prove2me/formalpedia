-- Prove2me | Theorems.hex_a6.hex_ac.Thm_SoberonConvexBody_SphereGeometry_integrable_sign_mul_continuous
-- name    : SoberonConvexBody.SphereGeometry.integrable_sign_mul_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:07:46.744461+00:00
-- url     : https://prove2.me/theorems/a6ac68a5-38f2-48b7-b239-d63bd271b788
-- title:
--   Sphere Geometry: integrable sign mul continuous
-- statement:
--   Bounded measurable signs can multiply any continuous sphere function.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L88-L95
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L88-L95

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.integrable_sign_mul_continuous
    (s f : UnitSphere -> Real) (hs : Measurable s)
    (habs : forall u, abs (s u) = 1) (hf : Continuous f) :
    Integrable (fun u => s u * f u) sphereVolume := by sorry
