-- Prove2me | Theorems.hex_b2.hex_42.Thm_LoeffenRenaud2010_Bridges_positive_window_mass_from_laplace_moments
-- name    : LoeffenRenaud2010.Bridges.positive_window_mass_from_laplace_moments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:01:24.871587+00:00
-- url     : https://prove2.me/theorems/b24292b1-3ca8-5de9-8771-6e7aed77d10d
-- title:
--   Laplace moments give convergence of positive window masses
-- statement:
--   Map the nonnegative half-line into the unit interval by the exponential and apply weak convergence to atom-free windows.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.positive_window_mass_from_laplace_moments (μs : ℕ → FiniteMeasure ℝ) (μ : FiniteMeasure ℝ)
    (hμ : (μ : Measure ℝ) univ ≠ 0)
    (hs : ∀ n, ∀ᵐ x ∂(μs n : Measure ℝ), 0 ≤ x)
    (hm : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x)
    (hAtom : ∀ x > (0 : ℝ), (μ : Measure ℝ) {x} = 0)
    (hLap : ∀ k : ℕ,
      Tendsto (fun n => ∫ x, Real.exp (-((k : ℝ)*x)) ∂(μs n : Measure ℝ)) atTop
        (𝓝 (∫ x, Real.exp (-((k : ℝ)*x)) ∂(μ : Measure ℝ)))) :
    ∀ a b, 0 < a → a < b → Tendsto (fun n => (μs n : Measure ℝ).real (Icc a b))
      atTop (𝓝 ((μ : Measure ℝ).real (Icc a b))) := by
  sorry
