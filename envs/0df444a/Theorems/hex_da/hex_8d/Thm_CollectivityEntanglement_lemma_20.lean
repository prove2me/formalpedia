-- Prove2me | Theorems.hex_da.hex_8d.Thm_CollectivityEntanglement_lemma_20
-- name    : CollectivityEntanglement.lemma_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:29.375372+00:00
-- url     : https://prove2.me/theorems/da8da75c-f380-53ad-8f5a-f883fd4a134c
-- title:
--   Lemma 20 — coupling-matrix estimates for f, W, R
-- statement:
--   For 0 ≤ α < D: f ≲ ℓΛ^{−(D−α)/2}, W ≥ 1/(4D^{2α}), and W ≍ 1 (0 ≤ α < (D+1)/2, D ≥ 1), log ℓΛ (α = (D+1)/2, D ≥ 2), ℓΛ^{2α−D−1} ((D+1)/2 < α < D, D ≥ 2). Furthermore R ≲ ℓΛ^{−D} (0 ≤ α < (2D+1)/4), ℓΛ^{−D}log ℓΛ (α = (2D+1)/4), ℓΛ^{4α−3D−1} ((2D+1)/4 < α < D). In particular R = o(1) whenever α < (3D+1)/4.
--
--   Differences from the source:
--   - reading: ≲ and ≍ with constants depending only on D and α (p. 78); R = o(1) → explicit constants c, C > 0 (depending only on D, α) uniform over even ℓ_Λ ≥ 2; o(1) as ∀ ε > 0 ∃ ℓ₀ ∀ even ℓ ≥ ℓ₀, R ≤ ε; reason: every right-hand side is positive for ℓ ≥ 2 and W > 0, so uniformity over all even ℓ ≥ 2 is equivalent to uniformity for large even ℓ
--   - encoding: the D ≥ 2 provisos of the second and third W-branches → not written; reason: for D = 1 the branches α ≥ (D+1)/2 = D do not occur since α < D
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 20, p. 78 (PDF 93)

import Mathlib
import Definitions.hex_7a.hex_95.Def_CollectivityEntanglement_SpinModels

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 20 (Supplementary p. 78, PDF 93). For `0 ≤ α < D` and the coupling matrix `F` of
Eq. (S.731), uniformly over even `ℓ_Λ ≥ 2` with constants depending only on `D, α`:
`f ≲ ℓ_Λ^{−(D−α)/2}`, `W ≥ 1/(4D^{2α})`, and `W ≍ 1` (`0 ≤ α < (D+1)/2`), `log ℓ_Λ`
(`α = (D+1)/2`, `D ≥ 2`), `ℓ_Λ^{2α−D−1}` (`(D+1)/2 < α < D`, `D ≥ 2`). Furthermore `R ≲ ℓ_Λ^{−D}`
(`0 ≤ α < (2D+1)/4`), `ℓ_Λ^{−D} log ℓ_Λ` (`α = (2D+1)/4`), `ℓ_Λ^{4α−3D−1}` (`(2D+1)/4 < α < D`). In
particular `R = o(1)` whenever `α < (3D+1)/4`. -/
theorem lemma_20 (D : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) :
    (∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 2 ≤ ℓ → Even ℓ →
      fF D ℓ α ≤ C * (ℓ : ℝ) ^ (-(((D : ℝ) - α) / 2))) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → Even ℓ → 1 / (4 * (D : ℝ) ^ (2 * α)) ≤ WF D ℓ α) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ℓ : ℕ, 2 ≤ ℓ → Even ℓ →
      let g : ℝ := if α < ((D : ℝ) + 1) / 2 then 1
        else if α = ((D : ℝ) + 1) / 2 then Real.log ℓ else (ℓ : ℝ) ^ (2 * α - D - 1)
      c * g ≤ WF D ℓ α ∧ WF D ℓ α ≤ C * g) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 2 ≤ ℓ → Even ℓ →
      RF D ℓ α ≤ C * (if α < (2 * (D : ℝ) + 1) / 4 then (ℓ : ℝ) ^ (-(D : ℝ))
        else if α = (2 * (D : ℝ) + 1) / 4 then (ℓ : ℝ) ^ (-(D : ℝ)) * Real.log ℓ
        else (ℓ : ℝ) ^ (4 * α - 3 * D - 1))) ∧
    (α < (3 * (D : ℝ) + 1) / 4 → ∀ ε : ℝ, 0 < ε → ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → Even ℓ →
      RF D ℓ α ≤ ε) := by sorry

end CollectivityEntanglement
