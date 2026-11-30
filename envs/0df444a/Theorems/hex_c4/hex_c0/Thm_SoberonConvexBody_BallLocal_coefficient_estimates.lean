-- Prove2me | Theorems.hex_c4.hex_c0.Thm_SoberonConvexBody_BallLocal_coefficient_estimates
-- name    : SoberonConvexBody.BallLocal.coefficient_estimates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:28.441308+00:00
-- url     : https://prove2.me/theorems/c4c05699-f3aa-5a33-a7f2-e13a9ddae502
-- title:
--   Ball Local: coefficient estimates
-- statement:
--   Local expansion with the real Jacobian retained in the leading terms.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L65-L161
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L65-L161

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid

theorem SoberonConvexBody.BallLocal.coefficient_estimates :
    ∃ delta : Real, 0 < delta ∧
      forall d c q, 0 ≤ d -> d < delta -> IsONFrame q ->
        (forall i, |c.offset i| ≤ d) -> (forall i, norm (c.normal i-q i) ≤ d) ->
        ∃ J : Real, 1/2 ≤ J ∧ J ≤ 2 ∧
          (forall i, |walsh ballMeasure c {i}+J*coordinateMoment {i}*c.offset i|
            ≤ remainderConstant*d^2) ∧
          (forall i j, i ≠ j ->
            |walsh ballMeasure c {i,j}-J*coordinateMoment {i,j}*
              inner Real (c.normal i) (c.normal j)| ≤ remainderConstant*d^2) ∧
          (forall I : Walsh4.Index, 3 ≤ I.card ->
            |walsh ballMeasure c I| ≤ remainderConstant*d^2) := by sorry
