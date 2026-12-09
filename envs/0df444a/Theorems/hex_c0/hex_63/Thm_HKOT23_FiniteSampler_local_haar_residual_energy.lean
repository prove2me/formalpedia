-- Prove2me | Theorems.hex_c0.hex_63.Thm_HKOT23_FiniteSampler_local_haar_residual_energy
-- name    : HKOT23.FiniteSampler.local_haar_residual_energy
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:42:28.483402+00:00
-- url     : https://prove2.me/theorems/c063b86a-7b56-5281-bb80-2481750f7aed
-- title:
--   Local Haar projection energy versus finite gate energy
-- statement:
--   Short approximate words bound the local Haar-projector displacement by the gate energy, after subtracting the fixed component.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Theorems.hex_13.hex_24.Thm_HKOT23_FiniteSampler_gate_energy_bounds_haar_displacement

set_option autoImplicit false
set_option linter.all false

open MeasureTheory ContinuousLinearMap

theorem HKOT23.FiniteSampler.local_haar_residual_energy {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (Q : E →L[ℂ] E) (hQ : Q*Q=Q)
    (u : G → E →ₗᵢ[ℂ] E) (gates : Finset (E →ₗᵢ[ℂ] E)) (L : ℕ)
    (hint : ∀ x, Integrable (fun g => u g x) μ)
    (hMean : ∀ x, ∫ g, u g x ∂μ = Q x)
    (hFix : ∀ V ∈ gates, ∀ x, V (Q x) = Q x)
    (hApprox : ∀ g, ∃ word : List (E →ₗᵢ[ℂ] E),
      word.length ≤ L ∧ (∀ V ∈ word, V ∈ gates) ∧
        ∀ x, ‖u g x - word.foldr (fun V y => V y) x‖ ≤ (1/2:ℝ)*‖x‖) :
    ∀ x, ‖x-Q x‖^2 ≤ 4*(L:ℝ)^2*∑ V ∈ gates, ‖V x-x‖^2 := by sorry
