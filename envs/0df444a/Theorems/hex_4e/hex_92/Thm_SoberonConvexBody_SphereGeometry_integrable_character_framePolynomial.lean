-- Prove2me | Theorems.hex_4e.hex_92.Thm_SoberonConvexBody_SphereGeometry_integrable_character_framePolynomial
-- name    : SoberonConvexBody.SphereGeometry.integrable_character_framePolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:05:56.043844+00:00
-- url     : https://prove2.me/theorems/4e92a3d7-9afe-5c81-8e2b-5ac9c46ecbca
-- title:
--   Sphere Geometry: integrable character frame Polynomial
-- statement:
--   The Sphere Geometry construction uses the integrable character frame Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L237-L242
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L237-L242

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

theorem SoberonConvexBody.SphereGeometry.integrable_character_framePolynomial
    (tau : Real) (q : Fin 4 -> V) (I : Finset (Fin 4)) :
    Integrable (fun u => coordinateCharacter I u * framePolynomial tau q u)
      sphereVolume := by sorry
