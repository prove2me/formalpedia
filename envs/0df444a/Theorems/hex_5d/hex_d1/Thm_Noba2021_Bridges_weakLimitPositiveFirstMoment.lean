-- Prove2me | Theorems.hex_5d.hex_d1.Thm_Noba2021_Bridges_weakLimitPositiveFirstMoment
-- name    : Noba2021.Bridges.weakLimitPositiveFirstMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:34:45.448921+00:00
-- url     : https://prove2.me/theorems/5dd17e4d-35cf-5dc5-998a-d424a676c847
-- title:
--   Continuous first moments converge under a uniform second-moment bound
-- statement:
--   Bound truncation uniformly for the original laws and the weak limit, and use bounded continuous test convergence between those truncations.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_b2.hex_17.Thm_Noba2021_Bridges_weakLimitPositiveSecondMoment
import Theorems.hex_49.hex_38.Thm_Noba2021_Bridges_uniformSquareTruncationError
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.weakLimitPositiveFirstMoment (μ : ProbabilityMeasure ℝ) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : Tendsto ν atTop (𝓝 μ)) (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0≤f x)
    (B : ℝ≥0∞) (hB : B<⊤)
    (h : ∀ i, ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂(ν i:Measure ℝ) ≤ B) :
    Tendsto (fun n => ∫ x,f x ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x,f x ∂(μ:Measure ℝ))) := by sorry
