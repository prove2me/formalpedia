-- Prove2me | Theorems.hex_b0.hex_09.Thm_Noba2021_Bridges_uniformGeneratorFromCutoffErrors
-- name    : Noba2021.Bridges.uniformGeneratorFromCutoffErrors
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:01:53.187379+00:00
-- url     : https://prove2.me/theorems/b0095349-80d7-5f1f-aa38-f480f1bc1653
-- title:
--   Uniform generator approximation by finite-jump cutoffs
-- statement:
--   The weak small-noise error and discarded generator integrals are controlled by the same vanishing quadratic jump energy. The fixed-cutoff first-order expansion then yields the full uniform generator approximation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.uniformGeneratorFromCutoffErrors (T : ℝ → ℝ → ℝ) (w Γ : ℝ → ℝ)
    (Q : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (energy : ℝ → ℝ) (C : ℝ) (hC : 0≤C)
    (hE : Tendsto energy (𝓝[>] (0:ℝ)) (𝓝 0))
    (hΓ : ∀ η, 0<η → η≤1 → ∀ x, |G η x-Γ x|≤C*energy η)
    (hT : ∀ η, 0<η → η≤1 → ∀ t, 0<t → ∀ x,
      |T t x-Q η t x|≤C*t*energy η)
    (hQ : ∀ η, 0<η → η≤1 → ∀ ε>0, ∃ δ>0, ∀ t, 0<t → t<δ →
      ∀ x, |Q η t x-w x-t*G η x|≤t*ε) :
    ∀ ε>0, ∃ δ>0, ∀ t, 0<t → t<δ → ∀ x, |T t x-w x-t*Γ x|≤t*ε := by sorry
