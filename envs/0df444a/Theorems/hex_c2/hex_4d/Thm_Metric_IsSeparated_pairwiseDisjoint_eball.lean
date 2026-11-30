-- Prove2me | Theorems.hex_c2.hex_4d.Thm_Metric_IsSeparated_pairwiseDisjoint_eball
-- name    : Metric.IsSeparated.pairwiseDisjoint_eball
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:09:02.693025+00:00
-- url     : https://prove2.me/theorems/c24dbc4c-8703-402e-b056-fadf776de43e
-- title:
--   Metric Is Separated: pairwise Disjoint eball
-- statement:
--   The source theorem `Metric.IsSeparated.pairwiseDisjoint_eball` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Metric.lean#L11-L21

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.MetricSpace.MetricSeparated



open ENNReal NNReal

theorem Metric.IsSeparated.pairwiseDisjoint_eball {E : Type*} [PseudoEMetricSpace E] {s : Set E}
    {ε : ℝ≥0∞} (hs : IsSeparated ε s) : s.PairwiseDisjoint (Metric.eball · (ε / 2)) := by sorry
