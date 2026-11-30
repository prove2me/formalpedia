-- Prove2me | Theorems.hex_bd.hex_1e.Thm_SoberonConvexBody_SphereGeometry_integrable_centered_character_mul_polynomial
-- name    : SoberonConvexBody.SphereGeometry.integrable_centered_character_mul_polynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:12:35.210307+00:00
-- url     : https://prove2.me/theorems/bd1e899c-4b58-5b19-9f00-6e98ed0c4def
-- title:
--   Sphere Geometry: integrable centered character mul polynomial
-- statement:
--   Integrability for the product before rotation.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L80-L91
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L80-L91

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.SphereGeometry

theorem SoberonConvexBody.SphereGeometry.integrable_centered_character_mul_polynomial
    (tau : Real) (q : Fin 4 -> V) (I : Walsh4.Index) :
    Integrable (fun u : UnitSphere =>
      Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I (u : V) *
        Tensors.tensorPolynomial tau (u : V)) sphereVolume := by sorry
