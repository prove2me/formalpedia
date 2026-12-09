-- Prove2me | Theorems.hex_55.hex_f4.Thm_Noba2021_Bridges_expectedVariationFromMeshes
-- name    : Noba2021.Bridges.expectedVariationFromMeshes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:07:57.519234+00:00
-- url     : https://prove2.me/theorems/55f41f55-ad65-5fb1-acaf-f3487157c90d
-- title:
--   Expected variation from finite mesh bounds
-- statement:
--   Fatou transfers expected variation bounds from finite monotone meshes to right-continuous paths.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.expectedVariationFromMeshes {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (T : ℝ≥0) (C : ℝ≥0∞)
    (Q : ℕ → ℝ≥0 → ℝ≥0) (u : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ)
    (hQ : ∀ k, Monotone (Q k))
    (hu : ∀ k, Monotone (u k))
    (himage : ∀ k, Q k '' Icc 0 T = u k '' Iic (N k))
    (hU : ∀ k, u k (N k) ≤ T)
    (hlim : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 T,
      Tendsto (fun k => X (Q k s) ω) atTop (𝓝 (X s ω)))
    (hm : ∀ s, Measurable (X s))
    (hed : ∀ s t : ℝ≥0, s ≤ t →
      (∫⁻ ω, edist (X s ω) (X t ω) ∂P) ≤ (↑(t-s) : ℝ≥0∞)*C) :
    (∫⁻ ω, eVariationOn (fun s => X s ω) (Icc 0 T) ∂P) ≤ (T : ℝ≥0∞)*C := by sorry
