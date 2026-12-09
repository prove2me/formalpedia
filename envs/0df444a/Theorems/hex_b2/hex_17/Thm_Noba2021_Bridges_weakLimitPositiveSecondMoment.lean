-- Prove2me | Theorems.hex_b2.hex_17.Thm_Noba2021_Bridges_weakLimitPositiveSecondMoment
-- name    : Noba2021.Bridges.weakLimitPositiveSecondMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:49.412302+00:00
-- url     : https://prove2.me/theorems/b2173907-6ba3-5598-87bf-95e7710baa38
-- title:
--   Preservation of a nonnegative continuous square-moment bound under weak convergence
-- statement:
--   Use Portmanteau and Fatou to pass a common square-moment bound to the weak limit and obtain integrability.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.weakLimitPositiveSecondMoment (μ : ProbabilityMeasure ℝ) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : Tendsto ν atTop (𝓝 μ)) (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0≤f x)
    (B : ℝ≥0∞) (hB : B<⊤)
    (h : ∀ i, ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂(ν i:Measure ℝ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂(μ:Measure ℝ))≤B ∧
    Integrable f (μ:Measure ℝ) ∧ (∀ i, Integrable f (ν i:Measure ℝ)) := by sorry
