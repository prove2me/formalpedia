-- Prove2me | Theorems.hex_4e.hex_47.Thm_SoberonConvexBody_SphereGeometry_integral_coordinateCharacter_eq_zero
-- name    : SoberonConvexBody.SphereGeometry.integral_coordinateCharacter_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:07:45.276044+00:00
-- url     : https://prove2.me/theorems/4e47566e-ff19-581f-aaa2-67f22c29d5f5
-- title:
--   Sphere Geometry: integral coordinate Character eq zero
-- statement:
--   The finite average of a nontrivial coordinate character vanishes.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L192-L205
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L192-L205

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

theorem SoberonConvexBody.SphereGeometry.integral_coordinateCharacter_eq_zero
    (I : Finset (Fin 4)) (hI : I.Nonempty) :
    (∫ u, coordinateCharacter I u ∂ sphereVolume) = 0 := by sorry
