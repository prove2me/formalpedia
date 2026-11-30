-- Prove2me | Theorems.hex_b9.hex_05.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam_deriv
-- name    : StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:50:21.509497+00:00
-- url     : https://prove2.me/theorems/b9058196-5c1f-5c23-a53d-d5d81a77e72c
-- title:
--   Strict Nested Smooth Jordan Exhaustion: closed Ball domain boundary Param deriv
-- statement:
--   The derivative of a closed-disk exhaustion contour is the usual tangent
--   to its standard circle parametrization.
--
--   Source: https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/SmoothJordanExhaustion.lean#L140-L146
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/SmoothJordanExhaustion.lean#L140-L146

import Definitions.hex_ff.hex_7b.Def_Operator_Crouzeix_ResolventContourHomotopy
import Definitions.hex_37.hex_35.Def_Operator_Crouzeix_PalenciaSmoothApproximation
import Definitions.hex_b2.hex_d1.Def_Operator_Crouzeix_PolynomialCauchyFromResolventMass
import Definitions.hex_8e.hex_87.Def_Operator_Crouzeix_ResolventCauchyKernel
import Definitions.hex_67.hex_56.Def_Operator_Crouzeix_ScalarCompanionBoundaryMeasureMass
import Definitions.hex_68.hex_3f.Def_Operator_Crouzeix_ScalarCompanionRadialAssembly
import Definitions.hex_13.hex_25.Def_Operator_Crouzeix_SmoothJordanExhaustion
set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Interval Real

theorem StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam_deriv
    (c : ℂ) (R : ℝ) (hR : 0 ≤ R) (n : ℕ) (t : ℝ) :
    deriv
        ((StrictNestedSmoothJordanExhaustion.closedBall c R hR).domain n).boundaryParam t =
      circleMap 0 (smoothApproxRadius n + R) t * I := by sorry
