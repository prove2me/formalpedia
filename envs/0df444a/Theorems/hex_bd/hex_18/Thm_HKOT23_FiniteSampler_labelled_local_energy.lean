-- Prove2me | Theorems.hex_bd.hex_18.Thm_HKOT23_FiniteSampler_labelled_local_energy
-- name    : HKOT23.FiniteSampler.labelled_local_energy
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:31:54.148893+00:00
-- url     : https://prove2.me/theorems/bd1846ec-f49e-5ee2-bda8-f21e19c32d65
-- title:
--   Local Haar displacement from labelled gate words
-- statement:
--   Suppose every represented group element is within operator norm 1/2 of a word of length at most L over a labelled family of gates. The squared distance to the Haar projection is at most 4L² times the sum of squared displacements over the labels. Distinct labels may induce the same operator.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ContinuousLinearMap

theorem HKOT23.FiniteSampler.labelled_local_energy {E G J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [Monoid G] [MeasurableSpace G] [Fintype J] (μ : Measure G) [IsProbabilityMeasure μ]
    (Q : E →L[ℂ] E) (hQ : Q*Q=Q)
    (ρ : G →* (E →L[ℂ] E)) (u : G → E →ₗᵢ[ℂ] E)
    (hu : ∀ g, (u g).toContinuousLinearMap = ρ g)
    (v : J → G) (L : ℕ)
    (hint : ∀ x, Integrable (fun g => u g x) μ)
    (hMean : ∀ x, ∫ g, u g x ∂μ = Q x)
    (hFix : ∀ j x, u (v j) (Q x) = Q x)
    (hApprox : ∀ g, ∃ word : List J,
      word.length ≤ L ∧ ‖ρ g - ρ (word.map v).prod‖ ≤ (1/2:ℝ)) :
    ∀ x, ‖x-Q x‖^2 ≤ 4*(L:ℝ)^2*∑ j, ‖u (v j) x-x‖^2 := by sorry
