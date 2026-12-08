-- Prove2me | Theorems.hex_92.hex_b0.Thm_CollectivityEntanglement_proposition_13
-- name    : CollectivityEntanglement.proposition_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:42.399618+00:00
-- url     : https://prove2.me/theorems/92b03a92-5008-523e-9b4a-cd1f42a30a8b
-- title:
--   Proposition 13 — regular-cut lower bounds and uniqueness for H_F
-- statement:
--   For every fixed D ≥ 1 and 0 ≤ α < D there exist c_{D,α} > 0 and ℓ0(D,α) such that every normalized pure ground state |Ω_F⟩ of (S.730), for even ℓΛ ≥ ℓ0(D,α), satisfies S_A(|Ω_F⟩) ≥ c_{D,α}·{log n (0 ≤ α < (D+1)/2, D ≥ 1); (log n)^2 (α = (D+1)/2, D ≥ 2); n^{(2α−D−1)/D}log n ((D+1)/2 < α < D, D ≥ 2)}. Moreover, if 0 ≤ α < (3D+1)/4, then for all sufficiently large even ℓΛ the ground state is unique and ∆_F ≥ 1 − o(1).
--
--   Differences from the source:
--   - encoding: normalized pure ground state |Ω_F⟩ → IsGroundVec: unit eigenvector for the lowest eigenvalue E₀(H_F) (degenerate ground spaces allowed); reason: same instances
--   - encoding: "for all sufficiently large even ℓ_Λ" → ∃ ℓ₀ with the statement for every even ℓ ≥ ℓ₀; reason: same instances
--   - reading: ∆_F ≥ 1 − o(1) → ∀ ε > 0 ∃ ℓ₂ ∀ even ℓ ≥ ℓ₂, ∆_F ≥ 1 − ε; reason: the brief’s reading of o(1) as a limit along even ℓ_Λ
--   - encoding: the D ≥ 2 provisos of the second and third branches → not written; reason: for D = 1 these branches do not occur since α < D = (D+1)/2
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 13, p. 77 (PDF 92)

import Mathlib
import Definitions.hex_7a.hex_95.Def_CollectivityEntanglement_SpinModels

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 13 (Supplementary p. 77, PDF 92). For every fixed `D ≥ 1` and `0 ≤ α < D` there are
`c_{D,α} > 0` and `ℓ₀(D,α)` such that every normalized pure ground state `|Ω_F⟩` of Eq. (S.730), for
even `ℓ_Λ ≥ ℓ₀`, satisfies `S_A(|Ω_F⟩) ≥ c_{D,α}·{log n (0 ≤ α < (D+1)/2); (log n)² (α = (D+1)/2,
D ≥ 2); n^{(2α−D−1)/D} log n ((D+1)/2 < α < D, D ≥ 2)}`. Moreover, if `0 ≤ α < (3D+1)/4`, then for all
sufficiently large even `ℓ_Λ` the ground state is unique and `∆_F ≥ 1 − o(1)`. -/
theorem proposition_13 (D : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) :
    (∃ c : ℝ, 0 < c ∧ ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → Even ℓ →
      ∀ ψ : Vec (microDims D ℓ 2), IsGroundVec (HF D ℓ α) ψ →
        c * (if α < ((D : ℝ) + 1) / 2 then Real.log (nSites D ℓ)
          else if α = ((D : ℝ) + 1) / 2 then Real.log (nSites D ℓ) ^ 2
          else (nSites D ℓ : ℝ) ^ ((2 * α - D - 1) / D) * Real.log (nSites D ℓ)) ≤
        entEntropy ψ (halfA D ℓ)) ∧
    (α < (3 * (D : ℝ) + 1) / 4 →
      (∃ ℓ1 : ℕ, ∀ ℓ : ℕ, ℓ1 ≤ ℓ → Even ℓ → E0 (HF D ℓ α) < E1 (HF D ℓ α)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ ℓ2 : ℕ, ∀ ℓ : ℕ, ℓ2 ≤ ℓ → Even ℓ → 1 - ε ≤ gapF D ℓ α) := by sorry

end CollectivityEntanglement
