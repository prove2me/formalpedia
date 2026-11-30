-- Prove2me | Theorems.hex_86.hex_7d.Thm_SoberonConvexBody_BallReflection_measurable_single
-- name    : SoberonConvexBody.BallReflection.measurable_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:59.2865+00:00
-- url     : https://prove2.me/theorems/867da380-7d72-5e30-a157-4707a73681fb
-- title:
--   Ball Reflection: measurable single
-- statement:
--   The Ball Reflection construction uses the measurable single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L164-L168
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L164-L168

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.measurable_single (a : E4) (t : Real) : Measurable (single a t) := by sorry
