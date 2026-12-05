-- Prove2me | Theorems.hex_74.hex_4e.Thm_Kyprianou_Ch08_StageB_laplace_occupation_limit_at_zero
-- name    : Kyprianou.Ch08.StageB.laplace_occupation_limit_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:57:47.676459+00:00
-- url     : https://prove2.me/theorems/744e1b5b-b861-5c7c-909a-34419e5c5d89
-- title:
--   Discounted nonnegative occupation integrals converge to undiscounted occupation
-- statement:
--   For a measurable nonnegative time reward, along any decreasing real discounts tending to zero the associated Laplace-weighted occupation integrals converge in the extended nonnegative reals to the undiscounted occupation.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.laplace_occupation_limit_at_zero (μ : Measure ℝ≥0) (g : ℝ≥0 → ℝ≥0∞) (hg : AEMeasurable g μ)
    (q : ℕ → ℝ) (hQ : Antitone q) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q n*(t:ℝ))) * g t ∂μ)
      atTop (𝓝 (∫⁻ t, g t ∂μ)) := by sorry
