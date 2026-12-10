-- Prove2me | Theorems.hex_b8.hex_f6.Thm_Mata2024_Bridges_finiteWeightedOccupation
-- name    : Mata2024.Bridges.finiteWeightedOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:32:49.398273+00:00
-- url     : https://prove2.me/theorems/b8f62bbb-184f-5936-b74e-b0a63479fa40
-- title:
--   Finite Weighted Occupation
-- statement:
--   Finite Weighted Occupation. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteWeightedOccupation {Ω T E : Type} [MeasurableSpace Ω] [MeasurableSpace T] [Countable E]
    (P : Measure Ω) (μ : Measure T) (s : Finset E) (p : E → ℝ) (f : E → T → Ω → ℝ)
    (hi : ∀ j ∈ s, p j ≠ 0 → ∀ᵐ ω ∂P, Integrable (fun t => f j t ω) μ)
    (ho : ∀ j ∈ s, p j ≠ 0 → Integrable (fun ω => ∫ t,f j t ω ∂μ) P) :
    (∫ ω, (∫ t, ∑ j ∈ s,p j*f j t ω ∂μ) ∂P) =
      ∑ j ∈ s,p j*(∫ ω,(∫ t,f j t ω ∂μ) ∂P) := by sorry
