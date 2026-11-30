-- Prove2me | Theorems.hex_4b.hex_d1.Thm_SoberonConvexBody_supportBody_ball_sandwich
-- name    : SoberonConvexBody.supportBody_ball_sandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:28.91714+00:00
-- url     : https://prove2.me/theorems/4bd1825b-db8d-4848-ada4-7fd337cbf75f
-- title:
--   Soberon Convex Body: support Body ball sandwich
-- statement:
--   The Wulff body lies between two concentric balls.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L206-L237
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L206-L237

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.supportBody_ball_sandwich
    {tau eps M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M) :
    Metric.closedBall (0 : E4) (1 - |eps| * M / 4) ⊆ supportBody tau eps ∧
    supportBody tau eps ⊆ Metric.closedBall (0 : E4) (1 + |eps| * M / 4) := by sorry
