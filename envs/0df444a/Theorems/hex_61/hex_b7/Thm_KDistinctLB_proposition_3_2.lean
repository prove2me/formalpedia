-- Prove2me | Theorems.hex_61.hex_b7.Thm_KDistinctLB_proposition_3_2
-- name    : KDistinctLB.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:56.287193+00:00
-- url     : https://prove2.me/theorems/61b76e71-2963-538e-900b-e196eb9f98cb
-- title:
--   Proposition 3.2 — uniform states after $t$ queries lie in $\mathcal X_{\le t}\otimes\mathcal A$
-- statement:
--   Let an algorithm with phase oracle over $\mathbb Z_q$ be run on the uniform superposition of all inputs, giving the uniform states $\psi_t,\psi'_t\in\mathcal X\otimes\mathcal A$ of Definition 3.1. Then for every $t$,
--   $$\psi_t,\ \psi'_t\in\mathcal X_{\le t}\otimes\mathcal A .$$
--   Each query can increase the Fourier support of the input register by at most one position; this is the starting point of every anti-concentration argument.
--
--   **Formalization Note** Membership in $\mathcal X_{\le t}\otimes\mathcal A$ is stated slice-wise (`InTensor`).
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 14, Proposition 3.2

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel

open Classical

namespace KDistinctLB

/-- **Proposition 3.2** (arXiv:2604.05133v2, p. 14). The uniform states of the algorithm satisfy
`ψ_t, ψ'_t ∈ X_{≤t} ⊗ A`. -/
theorem proposition_3_2 {n q : ℕ} [NeZero q] {W R : Type*} [Fintype W]
    [DecidableEq W] [Fintype R] (A : QueryAlg n q W R) (t : ℕ) :
    InTensor (Xle n q t) (A.psi t) ∧ InTensor (Xle n q t) (A.psi' t) := by sorry

end KDistinctLB
