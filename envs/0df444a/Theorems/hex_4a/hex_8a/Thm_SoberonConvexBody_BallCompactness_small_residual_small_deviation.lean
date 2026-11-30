-- Prove2me | Theorems.hex_4a.hex_8a.Thm_SoberonConvexBody_BallCompactness_small_residual_small_deviation
-- name    : SoberonConvexBody.BallCompactness.small_residual_small_deviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:38.828159+00:00
-- url     : https://prove2.me/theorems/4a8a4d09-ccec-5780-8d28-d4c7067209c9
-- title:
--   Ball Compactness: small residual small deviation
-- statement:
--   Compactness upgrades exact rigidity to qualitative localization.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L199-L225
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L199-L225

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.small_residual_small_deviation (zeta : Real) (hzeta : 0 < zeta) :
    ∃ r0 : Real, 0 < r0 ∧ forall p : Param,
      p ∈ compactConfigs -> lowResidual p < r0 -> deviation p < zeta := by sorry
