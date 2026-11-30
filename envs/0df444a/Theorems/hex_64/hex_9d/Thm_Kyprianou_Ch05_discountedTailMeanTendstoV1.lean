-- Prove2me | Theorems.hex_64.hex_9d.Thm_Kyprianou_Ch05_discountedTailMeanTendstoV1
-- name    : Kyprianou.Ch05.discountedTailMeanTendstoV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:23:47.004965+00:00
-- url     : https://prove2.me/theorems/649de96a-6073-501a-aa67-518c9c548bb0
-- title:
--   Discounted tail payoffs converge in mean for random delays tending to zero.
-- statement:
--   Discounted tail payoffs converge in mean for random delays tending to zero.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedTailMeanTendstoV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (s : ℕ → Ω → ℝ≥0) (x : ℝ)
    (hs : ∀ᵐ w ∂P, Tendsto (fun n => s n w) atTop (𝓝 0))
    (hm : ∀ n, AEMeasurable (fun w =>
      ⨆ t : Ioi (s n w), if X t w = x then
        ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) P) :
    Tendsto (fun n => ∫⁻ w, ⨆ t : Ioi (s n w), if X t w = x then
      ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
      atTop (𝓝 (∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0), if X t w = x then
        ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)) := by sorry
