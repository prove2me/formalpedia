-- Prove2me | Theorems.hex_ac.hex_98.Thm_Kyprianou_Ch10_Exercise102Repair_exponential_product_clock_avoids_passage
-- name    : Kyprianou.Ch10.Exercise102Repair.exponential_product_clock_avoids_passage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:20:35.867145+00:00
-- url     : https://prove2.me/theorems/ac989906-3bde-5ff2-8704-67be778ffc82
-- title:
--   An independent exponential observation does not equal a measurable passage time
-- statement:
--   Disintegrate the product by the path. Every finite time singleton has zero exponential mass and the clock is finite.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.exponential_product_clock_avoids_passage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (q : ℝ) (hq : 0 < q)
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) :
    ∀ᵐ p : Ω × ℝ ∂ P.prod (expMeasure q), (p.2.toNNReal : ℝ≥0∞) ≠ τ p.1 := by sorry
