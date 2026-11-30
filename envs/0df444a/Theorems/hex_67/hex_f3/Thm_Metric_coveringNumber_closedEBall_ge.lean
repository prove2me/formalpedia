-- Prove2me | Theorems.hex_67.hex_f3.Thm_Metric_coveringNumber_closedEBall_ge
-- name    : Metric.coveringNumber_closedEBall_ge
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:09:11.017317+00:00
-- url     : https://prove2.me/theorems/67f36f9a-c895-5447-81fe-a601edc3d17c
-- title:
--   Metric: covering Number closed EBall ge
-- statement:
--   The source theorem `Metric.coveringNumber_closedEBall_ge` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L246-L261

import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covering and packing numbers

### References
- Vershynin, High-Dimensional Probability (section 4.2)
-/


open EMetric Set Metric
open scoped ENNReal NNReal

section PseudoEMetricSpace

variable {E : Type*} [PseudoEMetricSpace E] {r ε ε' : ℝ≥0} {A B C : Set E}

end PseudoEMetricSpace



open MeasureTheory Measure

open Metric

section Measure

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} {A C : Set E}

end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ε : ℝ≥0}

theorem Metric.coveringNumber_closedEBall_ge (ε : ℝ≥0) (x : E) {r : ℝ≥0} (hr : r ≠ 0) :
    ((r / ε) ^ Module.finrank ℝ E : ℝ≥0∞) ≤ coveringNumber ε (closedEBall x r) := by sorry
