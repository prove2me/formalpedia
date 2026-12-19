-- Prove2me | Theorems.hex_5a.hex_63.Thm_RennerSymIndep_lemma_2
-- name    : RennerSymIndep.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:40.900694+00:00
-- url     : https://prove2.me/theorems/5a630ae3-de5d-5406-b42f-dc842aa7b85c
-- title:
--   Lemma 2: symmetric purification of a permutation-invariant operator on $\mathrm{Sym}^N(\mathcal H\otimes\mathcal K)$ (corrected: rank one for $\rho^N\neq0$)
-- statement:
--   Let $\mathcal H=\mathbb C^I$ be $d$-dimensional, $N\in\mathbb N$, and let $\rho^N$ be a nonnegative (positive semidefinite) operator on $\mathcal H^{\otimes N}$ with $\pi\rho^N\pi^\dagger=\rho^N$ for every $\pi\in S_N$. Then, with $\mathcal K=\mathbb C^I\cong\mathcal H$, there is a vector $\Psi\in\mathrm{Sym}^N(\mathcal H\otimes\mathcal K)\subseteq(\mathcal H\otimes\mathcal K)^{\otimes N}$ such that
--   $$\rho^N=\operatorname{tr}_{\mathcal K^{\otimes N}}(\bar\rho^N),\qquad\bar\rho^N:=|\Psi\rangle\langle\Psi|,$$
--   and $\bar\rho^N$ has rank one whenever $\rho^N\neq0$. Thus $\bar\rho^N$ is a rank-one (positive) operator on $\mathrm{Sym}^N(\mathcal H\otimes\mathcal K)$ purifying $\rho^N$.
--
--   Differences from the source:
--   - correction: a rank-one ρ̄^N with ρ^N = tr_{K^{⊗N}}(ρ̄^N) for every nonnegative permutation-invariant ρ^N, including ρ^N = 0 → ρ̄^N = |Ψ⟩⟨Ψ| with Ψ ∈ Sym^N(H ⊗ K) for every such ρ^N, and rank ρ̄^N = 1 whenever ρ^N ≠ 0 (Ψ = 0 when ρ^N = 0); reason: the printed claim is false at ρ^N = 0: for d = 1, N = 1 the partial trace over the one-dimensional K is the identity on 1×1 matrices, so tr_K(ρ̄) = ρ̄ ≠ 0 for every rank-one ρ̄; for a positive ρ̄ = |Ψ⟩⟨Ψ| and any d, tr_K|Ψ⟩⟨Ψ| = 0 forces Ψ = 0. The excluded case is only the rank claim at ρ^N = 0; every ρ^N ≠ 0 keeps the full claim
--   - reading: a rank-one operator ρ̄^N on Sym^N(H ⊗ K) → ρ̄^N = |Ψ⟩⟨Ψ| with Ψ ∈ Sym^N(H ⊗ K); reason: the sentence before the lemma (p. 6) calls ρ̄^N a purification on a symmetric subspace; a positive rank-one operator is |Ψ⟩⟨Ψ|, and it is an operator on Sym^N exactly when Ψ ∈ Sym^N
--   - encoding: K ≅ H and (H ⊗ K)^{⊗N} → K = ℂ^I; (H ⊗ K)^{⊗N} = EuclideanSpace ℂ (Fin N → I × I), site i carrying the pair (h_i, k_i), H first; Sym^N(H ⊗ K) = symSubspace (I × I) N; reason: the statement is invariant under the choice of the isomorphism K ≅ H and of the ordering of the tensor factors
--   - encoding: a d-dimensional (complex) Hilbert space H, H^{⊗m}, operators on it → H = ℂ^I = EuclideanSpace ℂ I with I a finite type, d = Fintype.card I; H^{⊗m} = EuclideanSpace ℂ (Fin m → I); operators are matrices indexed by Fin m → I; reason: every d-dimensional complex Hilbert space is unitarily isomorphic to ℂ^I with |I| = d, and every clause is invariant under such an isomorphism
-- source:
--   arXiv:quant-ph/0703069v1, Lemma 2, p. 6

import Mathlib
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace RennerSymIndep

/-- Lemma 2 (arXiv:quant-ph/0703069v1, p. 6), symmetric purification. Let `ρ` be a positive
semidefinite operator on `H^{⊗N}`, `H = ℂ^I`, with `π ρ π† = ρ` for every `π ∈ S_N`. Then there is a
vector `Ψ` in the symmetric subspace `Sym^N(H ⊗ K) ⊆ (H ⊗ K)^{⊗N}`, `K = ℂ^I ≅ H` (a site of
`(H ⊗ K)^{⊗N}` carries a label pair in `I × I`), such that `ρ = tr_{K^{⊗N}} |Ψ⟩⟨Ψ|`; the operator
`ρ̄ = |Ψ⟩⟨Ψ|` on `Sym^N(H ⊗ K)` has rank one whenever `ρ ≠ 0` (for `ρ = 0` no rank-one operator
works, and `Ψ = 0`). -/
theorem lemma_2 {I : Type*} [Fintype I] [DecidableEq I] (N : ℕ)
    (ρ : Matrix (Fin N → I) (Fin N → I) ℂ) (hρ : ρ.PosSemidef)
    (hsym : ∀ π : Equiv.Perm (Fin N), permMatrix π * ρ * (permMatrix π)ᴴ = ρ) :
    ∃ Ψ : EuclideanSpace ℂ (Fin N → I × I), Ψ ∈ symSubspace (I × I) N ∧
      ρ = ptraceK N (Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)) ∧
      (ρ ≠ 0 → (Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)).rank = 1) := by sorry

end RennerSymIndep
