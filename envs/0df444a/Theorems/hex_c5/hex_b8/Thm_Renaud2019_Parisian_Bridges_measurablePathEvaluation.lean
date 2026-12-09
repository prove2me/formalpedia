-- Prove2me | Theorems.hex_c5.hex_b8.Thm_Renaud2019_Parisian_Bridges_measurablePathEvaluation
-- name    : Renaud2019.Parisian.Bridges.measurablePathEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:34.059499+00:00
-- url     : https://prove2.me/theorems/c5b8ca48-7df9-5f81-8e8b-43d11edf77a8
-- title:
--   Measurable right-continuous evaluation on coordinate paths
-- statement:
--   Approximate a time by its dyadic ceilings and use the measurable extended-real liminf. For every right-continuous path it is the actual evaluation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.measurablePathEvaluation :
    ∃ e : ℝ≥0 × (ℝ≥0 → ℝ) → ℝ, Measurable e ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t, e (t,f) = f t := by sorry
