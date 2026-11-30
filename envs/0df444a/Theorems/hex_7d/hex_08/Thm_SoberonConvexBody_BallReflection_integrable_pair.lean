-- Prove2me | Theorems.hex_7d.hex_08.Thm_SoberonConvexBody_BallReflection_integrable_pair
-- name    : SoberonConvexBody.BallReflection.integrable_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:26.125775+00:00
-- url     : https://prove2.me/theorems/7d089789-dc10-5050-a535-4a80879e5dcb
-- title:
--   Ball Reflection: integrable pair
-- statement:
--   The Ball Reflection construction uses the integrable pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L173-L175
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L173-L175

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.integrable_pair (a b : E4) : Integrable (pair a b) ballMeasure := by sorry
