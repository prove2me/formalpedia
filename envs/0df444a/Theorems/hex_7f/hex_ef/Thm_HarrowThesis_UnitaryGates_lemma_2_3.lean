-- Prove2me | Theorems.hex_7f.hex_ef.Thm_HarrowThesis_UnitaryGates_lemma_2_3
-- name    : HarrowThesis.UnitaryGates.lemma_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:40:16.669492+00:00
-- url     : https://prove2.me/theorems/7fefe773-e5f9-5078-8226-af0c3ea718f6
-- title:
--   Lemma 2.3 (corrected: Eq. (2.2) normalisation $\operatorname{Tr}B_i^\dagger B_j=d_B\delta_{ij}$) — $|\Phi(M)\rangle$ has the Schmidt coefficients $\{\lambda_i\}$ of $M$
-- statement:
--   Let $d_A=\dim A=\dim A'$, $d_B=\dim B=\dim B'$ and let $M\in\mathcal L(\mathcal H_A\otimes\mathcal H_B)$ have Schmidt decomposition $M=\sum_{i=1}^m\sqrt{\lambda_i}A_i\otimes B_i$ with $\lambda_i>0$, $\operatorname{Tr}A_i^\dagger A_j=d_A\delta_{ij}$ and $\operatorname{Tr}B_i^\dagger B_j=d_B\delta_{ij}$. Then $|\Phi(M)\rangle:=(M_{AB}\otimes I_{A'B'})|\Phi_{d_A}\rangle_{AA'}|\Phi_{d_B}\rangle_{BB'}$ has Schmidt coefficients $\{\lambda_i\}$ across the cut $AA'|BB'$: there are orthonormal $(a_i)$ in $\mathcal H_{AA'}$ and $(b_i)$ in $\mathcal H_{BB'}$ with $|\Phi(M)\rangle=\sum_i\sqrt{\lambda_i}|a_i\rangle|b_i\rangle$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A, H_B with orthonormal bases; operators and vectors on H_A ⊗ H_B → finite types A, B; vectors A × B → ℂ, matrices indexed by A × B, Kronecker products; reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite X; same instances
--   - encoding: Hilbert spaces H_A, H_B (dimension ≥ 1) → [Nonempty A] [Nonempty B]; reason: a Hilbert space carrying a state has dimension ≥ 1; excludes only the zero space, where no state exists
--   - correction: Eq. (2.2): Tr A_i†A_j = d_A δ_ij and Tr B_i†B_j = δ_ij → Tr A_i†A_j = d_A δ_ij and Tr B_i†B_j = d_B δ_ij; reason: typo: the next sentence (p. 56) "Normalization means that Tr M†M = d_A d_B Σ_i λ_i" and the proof of Lemma 2.3 ("⟨a_i|a_j⟩ = Tr A_i†A_j/d_A = δ_ij and similarly ⟨b_i|b_j⟩ = δ_ij") both need Tr B_i†B_j = d_B δ_ij, the orthonormality for the inner product (X, Y) = Tr X†Y/dim H defined on p. 55. As printed the lemma is false: for d_A = d_B = 2 and M = I ⊗ I, A_1 = I, B_1 = I/√2 satisfy the printed normalisation with λ_1 = 2, but |Φ(M)⟩ = |Φ_2⟩|Φ_2⟩ has Schmidt coefficient 1 (DISPROOF.md)
--   - encoding: "|Φ(M)⟩ also has Schmidt coefficients {λ_i}" → ∃ orthonormal (a_i), (b_i) with |Φ(M)⟩ = Σ_i √λ_i |a_i⟩|b_i⟩ (IsSchmidtForm); reason: by the uniqueness clause of Proposition 2.1 this is what having those Schmidt coefficients means (also for non-normalized M, Σλ_i = ‖Φ(M)‖²)
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 2.3, p. 56

import Mathlib
import Definitions.hex_f6.hex_be.Def_HarrowThesis_UnitaryGates_Schmidt

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Lemma 2.3**, Harrow, arXiv:quant-ph/0512255v1, p. 56 (with the normalisation of Eq. (2.2)
corrected to `Tr B_i†B_j = d_B δ_ij`). Let `M ∈ L(H_A ⊗ H_B)` have Schmidt decomposition
`M = Σ_i √λ_i A_i ⊗ B_i` (`λ_i > 0`, `Tr A_i†A_j = d_A δ_ij`, `Tr B_i†B_j = d_B δ_ij`). Then
`|Φ(M)⟩ := (M_{AB} ⊗ I_{A′B′})|Φ_{d_A}⟩_{AA′}|Φ_{d_B}⟩_{BB′}` (`dim A′ = d_A`, `dim B′ = d_B`)
also has Schmidt coefficients `{λ_i}`: `|Φ(M)⟩ = Σ_i √λ_i |a_i⟩_{AA′}|b_i⟩_{BB′}` with orthonormal
`(a_i)`, `(b_i)`. -/
theorem lemma_2_3 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (M : Matrix (A × B) (A × B) ℂ) {m : ℕ} (lam : Fin m → ℝ)
    (MA : Fin m → Matrix A A ℂ) (MB : Fin m → Matrix B B ℂ) (hlam : ∀ i, 0 < lam i)
    (hA : ∀ i j, ((MA i)ᴴ * MA j).trace = if i = j then (Fintype.card A : ℂ) else 0)
    (hB : ∀ i j, ((MB i)ᴴ * MB j).trace = if i = j then (Fintype.card B : ℂ) else 0)
    (hM : M = ∑ i, ((Real.sqrt (lam i) : ℝ) : ℂ) • (MA i ⊗ₖ MB i)) :
    ∃ (a : Fin m → A × A → ℂ) (b : Fin m → B × B → ℂ),
      IsSchmidtForm (choiState M) lam a b := by sorry

end HarrowThesis.UnitaryGates
