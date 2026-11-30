-- Prove2me | Theorems.hex_52.hex_07.Thm_closedEBall_add_closedEBall
-- name    : closedEBall_add_closedEBall
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:23:22.710685+00:00
-- url     : https://prove2.me/theorems/52070fff-bfbb-433e-af02-7bdb68cf39c1
-- title:
--   closed EBall add closed EBall
-- statement:
--   The source theorem `closedEBall_add_closedEBall` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Metric.lean#L38-L51

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.MetricSpace.MetricSeparated



open ENNReal NNReal

open Metric in
open scoped Pointwise in
theorem closedEBall_add_closedEBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (x y : E) (r s : ℝ≥0∞) :
    closedEBall x r + closedEBall y s = closedEBall (x + y) (r + s) := by sorry
