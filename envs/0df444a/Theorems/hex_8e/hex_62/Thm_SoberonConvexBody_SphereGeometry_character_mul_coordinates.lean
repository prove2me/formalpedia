-- Prove2me | Theorems.hex_8e.hex_62.Thm_SoberonConvexBody_SphereGeometry_character_mul_coordinates
-- name    : SoberonConvexBody.SphereGeometry.character_mul_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:05:38.715415+00:00
-- url     : https://prove2.me/theorems/8e62e66e-af9d-5904-9439-a67dff118ad9
-- title:
--   Sphere Geometry: character mul coordinates
-- statement:
--   The character times the matching multilinear monomial is nonnegative.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L208-L213
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L208-L213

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

theorem SoberonConvexBody.SphereGeometry.character_mul_coordinates (I : Finset (Fin 4)) (u : UnitSphere) :
    coordinateCharacter I u * (∏ i ∈ I, (u : V) i) =
      absCoordinateProduct I u := by sorry
