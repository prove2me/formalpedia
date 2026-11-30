-- Prove2me | Theorems.hex_b9.hex_a2.Thm_SoberonConvexBody_BallReflection_integral_comp_ball_isometry
-- name    : SoberonConvexBody.BallReflection.integral_comp_ball_isometry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:04.822797+00:00
-- url     : https://prove2.me/theorems/b9a2d595-fe92-53cc-837f-8bc7bd5b79e8
-- title:
--   Ball Reflection: integral comp ball isometry
-- statement:
--   The Ball Reflection construction uses the integral comp ball isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L111-L130
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L111-L130

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.integral_comp_ball_isometry (e : E4 ≃ₗᵢ[Real] E4) (f : E4 -> Real) :
    (∫ x, f (e x) ∂ballMeasure) = ∫ x, f x ∂ballMeasure := by sorry
