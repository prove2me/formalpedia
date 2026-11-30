-- Prove2me | Theorems.hex_9d.hex_73.Thm_SoberonConvexBody_BallReflection_integrable_single
-- name    : SoberonConvexBody.BallReflection.integrable_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:15.428444+00:00
-- url     : https://prove2.me/theorems/9d73021e-07c8-5db6-8e1c-5392cce3f823
-- title:
--   Ball Reflection: integrable single
-- statement:
--   The Ball Reflection construction uses the integrable single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L170-L171
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L170-L171

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.integrable_single (a : E4) (t : Real) : Integrable (single a t) ballMeasure := by sorry
