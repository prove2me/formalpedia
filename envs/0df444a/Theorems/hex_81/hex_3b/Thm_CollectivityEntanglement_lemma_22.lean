-- Prove2me | Theorems.hex_81.hex_3b.Thm_CollectivityEntanglement_lemma_22
-- name    : CollectivityEntanglement.lemma_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:25.63788+00:00
-- url     : https://prove2.me/theorems/813bc357-0b72-5428-9271-91fda27ee8bf
-- title:
--   Lemma 22 — entanglement extraction S_A ≥ ((D−α)/256)W log ℓ_Λ
-- statement:
--   For fixed D ≥ 1, 0 ≤ α < D and all sufficiently large even ℓΛ, every normalized pure ground state of (S.730) satisfies S_A(|Ω_F⟩) ≥ ((D−α)/256) W log ℓΛ.
--
--   Differences from the source:
--   - encoding: normalized pure ground state |Ω_F⟩ → IsGroundVec: unit eigenvector for the lowest eigenvalue E₀(H_F) (degenerate ground spaces allowed); reason: same instances
--   - encoding: "for all sufficiently large even ℓ_Λ" → ∃ ℓ₀ with the statement for every even ℓ ≥ ℓ₀; reason: same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 22, p. 85 (PDF 100)

import Mathlib
import Definitions.hex_7a.hex_95.Def_CollectivityEntanglement_SpinModels

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 22 (Supplementary p. 85, PDF 100). For fixed `D ≥ 1`, `0 ≤ α < D` and all sufficiently
large even `ℓ_Λ`, every normalized pure ground state of `H_F` (Eq. (S.730)) satisfies
`S_A(|Ω_F⟩) ≥ ((D − α)/256) W log ℓ_Λ`, `A = {x₁ < ℓ_Λ/2}`. -/
theorem lemma_22 (D : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) :
    ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → Even ℓ → ∀ ψ : Vec (microDims D ℓ 2), IsGroundVec (HF D ℓ α) ψ →
      ((D : ℝ) - α) / 256 * WF D ℓ α * Real.log ℓ ≤ entEntropy ψ (halfA D ℓ) := by sorry

end CollectivityEntanglement
