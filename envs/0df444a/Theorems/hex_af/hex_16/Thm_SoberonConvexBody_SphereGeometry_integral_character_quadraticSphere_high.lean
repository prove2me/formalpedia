-- Prove2me | Theorems.hex_af.hex_16.Thm_SoberonConvexBody_SphereGeometry_integral_character_quadraticSphere_high
-- name    : SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere_high
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:40.96992+00:00
-- url     : https://prove2.me/theorems/af1695e3-77e3-5d2f-ad77-965327f586c5
-- title:
--   Sphere Geometry: integral character quadratic Sphere high
-- statement:
--   The Sphere Geometry construction uses the integral character quadratic Sphere high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L203-L219
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L203-L219

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere_high
    (I : Finset (Fin 4)) (hI : 3 ≤ I.card)
    (a : Real) (b : Fin 4 -> Real) (m : Fin 4 -> Fin 4 -> Real) :
    (∫ u : UnitSphere, coordinateCharacter I u * quadraticSphere a b m u
      ∂sphereVolume) = 0 := by sorry
