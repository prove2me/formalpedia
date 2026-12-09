-- Prove2me | Theorems.hex_ad.hex_57.Thm_HKOT23_FiniteSampler_lazy_gate_average_properties
-- name    : HKOT23.FiniteSampler.lazy_gate_average_properties
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:42:19.487533+00:00
-- url     : https://prove2.me/theorems/ad57202d-cfd7-5e13-a2fb-ae6549282de6
-- title:
--   Symmetry and positivity of a padded finite gate average
-- statement:
--   Inverse pairing gives symmetry, and enough identity codes give nonnegative quadratic form. The added identity codes contribute zero gate energy.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false

open ContinuousLinearMap InnerProductSpace

theorem HKOT23.FiniteSampler.lazy_gate_average_properties {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Type*} [Fintype J] (N : ℕ) (hN : 0 < N)
    (emb : J ↪ Fin N) (V : Fin N → E →ₗᵢ[ℂ] E)
    (τ : Equiv.Perm (Fin N))
    (hInv : ∀ j x y, inner ℂ (V j x) y = inner ℂ x (V (τ j) y))
    (idle : ∀ j, j ∉ Set.range emb → ∀ x, V j x = x)
    (hHalf : 2*Fintype.card J ≤ N) :
    let T : E →L[ℂ] E := (N:ℂ)⁻¹ • ∑ j, (V j).toContinuousLinearMap
    T.IsSymmetric ∧ (∀ x, 0 ≤ (inner ℂ (T x) x).re) ∧
      ∀ x, (∑ j : J, ‖V (emb j) x-x‖^2) = ∑ j : Fin N, ‖V j x-x‖^2 := by sorry
