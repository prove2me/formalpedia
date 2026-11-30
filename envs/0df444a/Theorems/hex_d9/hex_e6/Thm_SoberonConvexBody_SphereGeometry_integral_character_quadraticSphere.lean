-- Prove2me | Theorems.hex_d9.hex_e6.Thm_SoberonConvexBody_SphereGeometry_integral_character_quadraticSphere
-- name    : SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:04.847277+00:00
-- url     : https://prove2.me/theorems/d9e62630-dca4-59e0-a1f8-f750adec059f
-- title:
--   Sphere Geometry: integral character quadratic Sphere
-- statement:
--   The Sphere Geometry construction uses the integral character quadratic Sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L146-L201
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L146-L201

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere (I : Finset (Fin 4)) (hI : I.Nonempty)
    (a : Real) (b : Fin 4 -> Real) (m : Fin 4 -> Fin 4 -> Real) :
    (∫ u : UnitSphere, coordinateCharacter I u * quadraticSphere a b m u
      ∂sphereVolume) =
    (∑ i : Fin 4, b i * (if I = {i} then coordinateMoment {i} else 0)) +
    (∑ i : Fin 4, ∑ j : Fin 4,
      m i j * (if i ≠ j ∧ I = {i,j} then coordinateMoment {i,j} else 0)) := by sorry
