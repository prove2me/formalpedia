-- Prove2me | Theorems.hex_d9.hex_18.Thm_SoberonConvexBody_SphereGeometry_integral_character_framePolynomial_high023
-- name    : SoberonConvexBody.SphereGeometry.integral_character_framePolynomial_high023
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:25.53332+00:00
-- url     : https://prove2.me/theorems/d918e0f1-3bd0-58dd-a016-3789d7114cdf
-- title:
--   Sphere Geometry: integral character frame Polynomial high023
-- statement:
--   The exact high-character integral, retaining its concrete sphere moment.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L316-L345
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L316-L345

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

theorem SoberonConvexBody.SphereGeometry.integral_character_framePolynomial_high023
    (tau : Real) (q : Fin 4 -> V) :
    (∫ u, coordinateCharacter {0,2,3} u * framePolynomial tau q u
      ∂ sphereVolume) =
      6 * coordinateMoment {0,2,3} * Tensors.A tau (q 0) (q 2) (q 3) := by sorry
