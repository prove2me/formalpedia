-- Prove2me | Theorems.hex_b2.hex_96.Thm_SoberonConvexBody_BallCompactness_continuousOn_lowResidual
-- name    : SoberonConvexBody.BallCompactness.continuousOn_lowResidual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:58.296421+00:00
-- url     : https://prove2.me/theorems/b29601c1-b2f9-43d3-a5c6-8ea23ed686c5
-- title:
--   Ball Compactness: continuous On low Residual
-- statement:
--   The Ball Compactness construction uses the continuous On low Residual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L187-L196
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L187-L196

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.continuousOn_lowResidual : ContinuousOn lowResidual compactConfigs := by sorry
