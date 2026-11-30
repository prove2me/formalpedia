-- Prove2me | Theorems.hex_d1.hex_13.Thm_Kyprianou_Ch05_discountedFiniteStopMeanLimitV1
-- name    : Kyprianou.Ch05.discountedFiniteStopMeanLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:27:40.871995+00:00
-- url     : https://prove2.me/theorems/d11369ae-e6b2-57a5-bfaf-18053ef78b92
-- title:
--   Removing a vanishing exponential discount preserves the limiting mean of bounded measurable payoffs.
-- statement:
--   Removing a vanishing exponential discount preserves the limiting mean of bounded measurable payoffs.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedFiniteStopMeanLimitV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℕ → Ω → ℝ≥0) (g : ℕ → Ω → ℝ≥0∞)
    (hs : ∀ n, AEMeasurable (s n) P) (hg : ∀ n, AEMeasurable (g n) P)
    (hc : ∀ᵐ w ∂P, Tendsto (fun n => s n w) atTop (𝓝 0))
    (hb : ∀ n w, g n w ≤ 1) (L : ℝ≥0∞)
    (hL : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (Real.exp (-(s n w : ℝ))) *
      g n w ∂P) atTop (𝓝 L)) :
    Tendsto (fun n => ∫⁻ w, g n w ∂P) atTop (𝓝 L) := by sorry
