-- Prove2me | Theorems.hex_cc.hex_0c.Thm_SoberonConvexBody_SphereGeometry_integral_centered_polynomial_high012
-- name    : SoberonConvexBody.SphereGeometry.integral_centered_polynomial_high012
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:12:49.636839+00:00
-- url     : https://prove2.me/theorems/cc0c5bc8-3690-57ee-85e0-f5d3279e9984
-- title:
--   Sphere Geometry: integral centered polynomial high012
-- statement:
--   Exact rotated sphere integral for high character 012.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L130-L139
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L130-L139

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

theorem SoberonConvexBody.SphereGeometry.integral_centered_polynomial_high012
    (tau : Real) (q : Fin 4 -> V) (hq : Tensors.IsONFrame q) :
    (∫ u : UnitSphere,
      Cells.signCharacter ⟨ q, fun _ => 0 ⟩ {0,1,2} (u : V) *
        Tensors.tensorPolynomial tau (u : V) ∂ sphereVolume) =
      6 * coordinateMoment {0,1,2} * Tensors.A tau (q 0) (q 1) (q 2) := by sorry
