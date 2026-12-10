-- Prove2me | Theorems.hex_7f.hex_50.Thm_ExactEmbezzlement_proposition_2_4
-- name    : ExactEmbezzlement.proposition_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:41.942094+00:00
-- url     : https://prove2.me/theorems/7f50be78-8d03-58a3-a79f-03db0b1ca424
-- title:
--   Proposition 2.4 — saturation of $\sum A_i^*A_i\le I$
-- statement:
--   Let $\psi\in H$ be a unit vector and $A_0,\dots,A_{d-1}\in B(H)$ with $\sum_iA_i^*A_i\le I$ and $\langle A_i^*A_i\psi,\psi\rangle=\alpha_i^2$ for every $i$ (where $\sum_i\alpha_i^2=1$). Then
--   $$\sum_{i=0}^{d-1}A_i^*A_i\psi=\psi .$$
--
--   Differences from the source:
--   - encoding: Σ A_i^* A_i ≤ I → I − Σ A_i^* A_i is a positive operator (`IsPositive`); reason: the operator order on B(H)
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Proposition 2.4, p. 6 (PDF page 6)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Proposition 2.4 (arXiv:2605.22713v2, p. 6): if `Σ_i A_i^* A_i ≤ I` and
`⟨A_i^* A_i ψ, ψ⟩ = α_i²` for every `i`, for a unit vector `ψ`, then `Σ_i A_i^* A_i ψ = ψ`. -/
theorem proposition_2_4 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ψ : H) (hψ : ‖ψ‖ = 1)
    (A : Fin d → H →L[ℂ] H) (hle : (1 - ∑ i, star (A i) * A i).IsPositive)
    (hval : ∀ i, marginal ψ (star (A i) * A i) = ((φ.α i ^ 2 : ℝ) : ℂ)) :
    (∑ i, star (A i) * A i) ψ = ψ := by sorry

end ExactEmbezzlement
