-- Prove2me | Theorems.hex_ce.hex_a0.Thm_Metric_le_measure_of_isSeparated
-- name    : Metric.le_measure_of_isSeparated
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:11:10.358988+00:00
-- url     : https://prove2.me/theorems/cea0b3c5-424f-4a68-8665-9c9bc78803bc
-- title:
--   Metric: le measure of is Separated
-- statement:
--   The source theorem `Metric.le_measure_of_isSeparated` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L178-L197

import Definitions.hex_7c.hex_47.Def_BrownianMotion_Continuity_CoveringNumber_F000_BM8fd8dc52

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

theorem Metric.le_measure_of_isSeparated (hC : IsSeparated ε C) (h_subset : C ⊆ A) :
    C.encard * μ (closedEBall (0 : E) (ε / 2))
      ≤ μ (A + closedEBall (0 : E) (ε / 2)) := by sorry
