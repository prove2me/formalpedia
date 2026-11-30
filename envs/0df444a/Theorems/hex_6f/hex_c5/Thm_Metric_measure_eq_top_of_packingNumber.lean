-- Prove2me | Theorems.hex_6f.hex_c5.Thm_Metric_measure_eq_top_of_packingNumber
-- name    : Metric.measure_eq_top_of_packingNumber
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:10:58.830958+00:00
-- url     : https://prove2.me/theorems/6fc5296e-6c56-5701-b807-ca196404856e
-- title:
--   Metric: measure eq top of packing Number
-- statement:
--   The source theorem `Metric.measure_eq_top_of_packingNumber` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L207-L212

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



open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} {A C : Set E}

theorem Metric.measure_eq_top_of_packingNumber (A : Set E) (hε : ε ≠ 0) (h : packingNumber ε A = ⊤) :
    μ (A + closedEBall (0 : E) (ε / 2)) = ∞ := by sorry
