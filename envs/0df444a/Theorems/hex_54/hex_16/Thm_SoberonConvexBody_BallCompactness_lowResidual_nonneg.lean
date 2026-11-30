-- Prove2me | Theorems.hex_54.hex_16.Thm_SoberonConvexBody_BallCompactness_lowResidual_nonneg
-- name    : SoberonConvexBody.BallCompactness.lowResidual_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:39.589465+00:00
-- url     : https://prove2.me/theorems/5416e78c-24a5-401f-8099-4c75018ddf5c
-- title:
--   Ball Compactness: low Residual nonneg
-- statement:
--   The Ball Compactness construction uses the low Residual nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L150-L150
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L150-L150

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.lowResidual_nonneg (p : Param) : 0 ≤ lowResidual p := by sorry
