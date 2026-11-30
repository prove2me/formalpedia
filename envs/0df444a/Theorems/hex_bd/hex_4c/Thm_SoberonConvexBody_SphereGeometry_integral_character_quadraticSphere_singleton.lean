-- Prove2me | Theorems.hex_bd.hex_4c.Thm_SoberonConvexBody_SphereGeometry_integral_character_quadraticSphere_singleton
-- name    : SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:41.88244+00:00
-- url     : https://prove2.me/theorems/bd4c52b4-13a7-596d-873f-9edd7b1623d9
-- title:
--   Sphere Geometry: integral character quadratic Sphere singleton
-- statement:
--   The Sphere Geometry construction uses the integral character quadratic Sphere singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L221-L233
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L221-L233

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere_singleton
    (k : Fin 4) (a : Real) (b : Fin 4 -> Real)
    (m : Fin 4 -> Fin 4 -> Real) :
    (∫ u : UnitSphere, coordinateCharacter {k} u * quadraticSphere a b m u
      ∂sphereVolume) = b k * coordinateMoment {k} := by sorry
