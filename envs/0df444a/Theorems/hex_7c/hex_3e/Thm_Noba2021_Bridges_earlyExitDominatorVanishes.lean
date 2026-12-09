-- Prove2me | Theorems.hex_7c.hex_3e.Thm_Noba2021_Bridges_earlyExitDominatorVanishes
-- name    : Noba2021.Bridges.earlyExitDominatorVanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:31:10.825372+00:00
-- url     : https://prove2.me/theorems/7c3eb1c3-5198-586a-a3cf-f6f0ade8dfdc
-- title:
--   Integrable early-exit contribution vanishes as the horizon shrinks
-- statement:
--   Dominated convergence over stop-before-horizon events when the stopping time is positive almost surely.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.earlyExitDominatorVanishes {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) (hpos : ∀ᵐ ω ∂P, 0<τ ω)
    (H : Ω → ℝ) (hH : Integrable H P) :
    Tendsto (fun t : ℝ≥0 => ∫ ω in {ω | τ ω < (t:WithTop ℝ≥0)}, |H ω| ∂P) (𝓝 0) (𝓝 0) := by sorry
