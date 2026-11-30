-- Prove2me | Theorems.hex_8a.hex_a6.Thm_SoberonConvexBody_SphereGeometry_continuous_quadraticSphere
-- name    : SoberonConvexBody.SphereGeometry.continuous_quadraticSphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:17.420126+00:00
-- url     : https://prove2.me/theorems/8aa690bb-c321-5f93-897f-11f75450fb34
-- title:
--   Sphere Geometry: continuous quadratic Sphere
-- statement:
--   The Sphere Geometry construction uses the continuous quadratic Sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L129-L132
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereQuadratic.lean#L129-L132

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.continuous_quadraticSphere (a : Real) (b : Fin 4 -> Real)
    (m : Fin 4 -> Fin 4 -> Real) : Continuous (quadraticSphere a b m) := by sorry
