-- Prove2me | Theorems.hex_9a.hex_f3.Thm_KeylQIT_Channels_theorem_2_3_4
-- name    : KeylQIT.Channels.theorem_2_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:58.100578+00:00
-- url     : https://prove2.me/theorems/9af34248-298e-5931-90c4-de72711f2ac7
-- title:
--   Theorem 2.3.4 (duality lemma) — $\rho=(\mathrm{Id}\otimes T^*)\sigma$ with $\sigma$ pure and $T$ a channel, unique up to a unitary when $\operatorname{tr}_H\sigma$ is faithful
-- statement:
--   Let $H,H_1$ be finite-dimensional Hilbert spaces and $\rho$ a density operator on $H\otimes H_1$.
--
--   1. There are a finite-dimensional Hilbert space $K$, a pure state $\sigma=|\Psi\rangle\langle\Psi|$ on $H\otimes K$ and a channel (unital completely positive map) $T:B(H_1)\to B(K)$ with $\rho=(\mathrm{Id}\otimes T^*)\sigma$ (2.17), where $\mathrm{Id}$ is the identity on $B^*(H)$ and $T^*$ the dual of $T$.
--   2. The pure state $\sigma$ can be chosen such that $\operatorname{tr}_H(\sigma)$ has no zero eigenvalue.
--   3. In this case $T$ and $\sigma$ are uniquely determined up to unitary equivalence: if $(K,\sigma,T)$ and $(\tilde K,\tilde\sigma,\tilde T)$ both satisfy (2.17), with $\sigma,\tilde\sigma$ pure, $T,\tilde T$ channels and $\operatorname{tr}_H\sigma$, $\operatorname{tr}_H\tilde\sigma$ without zero eigenvalue, then there is a unitary $U:\tilde K\to K$ with $\tilde\sigma=(\mathbb 1\otimes U)^*\sigma(\mathbb 1\otimes U)$ and $\tilde T(\cdot)=U^*T(\cdot)U$.
--
--   Differences from the source:
--   - reading: "In this case T and σ are uniquely determined … if σ̃, T̃ with ρ = (Id ⊗ T̃*)σ̃ are given" → the uniqueness clause assumes of (σ̃, T̃) what it assumes of (σ, T): σ̃ pure, T̃ a channel, tr_H σ̃ without zero eigenvalue; reason: "in this case" qualifies the decomposition being compared; without faithfulness of tr_H σ̃ the clause is false: take K̃ = K ⊕ ℂ, σ̃ = σ embedded in H ⊗ K̃ and T̃(A) = T(A) ⊕ (tr A / d1); then ρ = (Id ⊗ T̃*)σ̃ but no unitary K̃ → K exists
--   - encoding: pure state σ on H ⊗ K; "tr_H(σ) has no zero eigenvalue" → σ = |Ψ⟩⟨Ψ| for a unit vector Ψ; ∀ v, (tr_H σ) v = 0 → v = 0; reason: pure states are the projectors onto unit vectors; an operator has no zero eigenvalue iff its kernel is trivial; same instances
--   - encoding: (Id ⊗ T*)σ with T* : B*(K) → B*(H1) the dual of T → idTensorDual T σ, the operator with tr[(idTensorDual T σ)(B ⊗ A)] = tr[σ(B ⊗ T A)], given by its matrix entries; reason: the book defines T* by duality, T*ρ(A) = ρ(TA) (p. 20); the matrix formula is the unique operator with that property; same instances
--   - encoding: finite-dimensional Hilbert spaces H, K, … (p. 12: "we can choose H = C^d") → ℂ^n for a finite index type n (Fintype n); H ⊗ K = ℂ^(n × m); operators are matrices, V* is the conjugate transpose; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 2.3.4, p. 21

import Mathlib
import Definitions.hex_0e.hex_f1.Def_KeylQIT_Channels_partialTrace
import Definitions.hex_b5.hex_78.Def_KeylQIT_Channels_IsDensityOperator
import Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive
import Definitions.hex_57.hex_8e.Def_KeylQIT_Channels_idTensorDual

open scoped Matrix Kronecker

namespace KeylQIT.Channels

/-- **Theorem 2.3.4 (duality lemma)**, Keyl, arXiv:quant-ph/0202122v1, p. 21. Let `ρ` be a density
operator on `H ⊗ H₁`.

1. There are a Hilbert space `K`, a pure state `σ = |Ψ⟩⟨Ψ|` on `H ⊗ K` and a channel
   `T : B(H₁) → B(K)` (unital, completely positive) with `ρ = (Id ⊗ T*)σ` (2.17);
2. `σ` can be chosen so that `tr_H(σ)` has no zero eigenvalue;
3. in this case `T` and `σ` are unique up to unitary equivalence: if `(K, Ψ, T)` and
   `(K̃, Ψ̃, T̃)` both satisfy (2.17) with `tr_H(σ)`, `tr_H(σ̃)` free of zero eigenvalues, there is
   a unitary `U : K̃ → K` with `σ̃ = (1 ⊗ U)* σ (1 ⊗ U)` and `T̃(·) = U* T(·) U`. -/
theorem theorem_2_3_4 {n n1 : Type} [Fintype n] [DecidableEq n] [Fintype n1] [DecidableEq n1]
    (ρ : Matrix (n × n1) (n × n1) ℂ) (hρ : IsDensityOperator ρ) :
    (∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (Ψ : n × k → ℂ)
        (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ),
      star Ψ ⬝ᵥ Ψ = 1 ∧ IsChannel T ∧ ρ = idTensorDual T (ketbra Ψ)) ∧
    (∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (Ψ : n × k → ℂ)
        (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ),
      star Ψ ⬝ᵥ Ψ = 1 ∧ IsChannel T ∧ ρ = idTensorDual T (ketbra Ψ) ∧
      ∀ v : k → ℂ, partialTraceLeft (ketbra Ψ) *ᵥ v = 0 → v = 0) ∧
    (∀ (k k' : Type) [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k']
      (Ψ : n × k → ℂ) (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ)
      (Ψ' : n × k' → ℂ) (T' : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k' k' ℂ),
      star Ψ ⬝ᵥ Ψ = 1 → IsChannel T → ρ = idTensorDual T (ketbra Ψ) →
      (∀ v : k → ℂ, partialTraceLeft (ketbra Ψ) *ᵥ v = 0 → v = 0) →
      star Ψ' ⬝ᵥ Ψ' = 1 → IsChannel T' → ρ = idTensorDual T' (ketbra Ψ') →
      (∀ v : k' → ℂ, partialTraceLeft (ketbra Ψ') *ᵥ v = 0 → v = 0) →
      ∃ U : Matrix k k' ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        ketbra Ψ' = ((1 : Matrix n n ℂ) ⊗ₖ U)ᴴ * ketbra Ψ * ((1 : Matrix n n ℂ) ⊗ₖ U) ∧
        ∀ A : Matrix n1 n1 ℂ, T' A = Uᴴ * T A * U) := by sorry

end KeylQIT.Channels
