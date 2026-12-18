-- Prove2me | Theorems.hex_c4.hex_44.Thm_InfoPotentialQIC_lemma_3_2
-- name    : InfoPotentialQIC.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:34.484286+00:00
-- url     : https://prove2.me/theorems/c44461b2-9753-550d-9cb5-7ee6f9cb7b02
-- title:
--   Lemma 3.2 — variational representation of $F_u$ and of the information potential
-- statement:
--   Let $\rho,\sigma$ be positive semidefinite with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ and $u>0$. Then $F_u(\rho,\sigma)=\max_ML^{(u)}_{\rho,\sigma}(M)$, the maximum over operators $M$ on $\operatorname{supp}\sigma$; the maximum is attained at the solution $M_u$ of $\rho M_u+uM_u\sigma=\rho-\sigma$, and $M_u$ is the only maximizer on $\operatorname{supp}\sigma$. Consequently, for every positive definite density operator $\alpha_T$ and every state $\omega_{TK}$,
--   $$V(\omega,T,K)=\int_1^2\max_ML^{(u)}_{\omega_{TK},\alpha_T\otimes\omega_K}(M)\,du,$$
--   the maximum over operators on $H_T\otimes\operatorname{supp}\omega_K$.
--
--   Differences from the source:
--   - encoding: the maximum over linear operators on supp σ, maximizer M_u → `IsGreatest` of the set of values L(M) with M = P_σ M P_σ, plus: M_u = P_σ M_u P_σ solves ρM_u + uM_uσ = ρ − σ, attains F_u, and is the only maximizer on supp σ; for V, `sSup` of the values over M = (I ⊗ P_{ω_K}) M (I ⊗ P_{ω_K}); reason: an operator on supp σ extended by zero is exactly a matrix with M = P M P; 'the maximizer is the solution' is the attainment and uniqueness statement the paper's completing-the-square proves
--   - encoding: ⟨ρ − σ, M⟩ and Tr(ρMM†), Tr(σM†M) → real parts of the traces; reason: these quantities are real for the Hermitian M_u and positive semidefinite ρ, σ
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 3.2, p. 11

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 3.2 (variational representation), p. 11.
For positive semidefinite `ρ, σ` with `supp ρ ⊆ supp σ` and `u > 0`:
`F_u(ρ, σ) = max_M L^{(u)}_{ρ,σ}(M)`, the maximum over operators on `supp σ` (extended by zero), and
the maximizer is the solution `M_u` of `ρ M_u + u M_u σ = ρ − σ` (the unique maximizer on
`supp σ`). Substituting `ρ = ω_TK`, `σ = α_T ⊗ ω_K`, with the maximum over operators on
`H_T ⊗ supp ω_K`, gives `V(ω, T, K) = ∫_1^2 max_M L^{(u)}_{ω_TK, α_T ⊗ ω_K}(M) du`. -/
theorem lemma_3_2 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) :
    (IsGreatest {L : ℝ | ∃ M : Matrix ι ι ℂ, M = suppProj σ * M * suppProj σ ∧ L = Lvar u ρ σ M}
        (Fu u ρ σ) ∧
      fuSolution u ρ σ = suppProj σ * fuSolution u ρ σ * suppProj σ ∧
      ρ * fuSolution u ρ σ + (u : ℂ) • (fuSolution u ρ σ * σ) = ρ - σ ∧
      Lvar u ρ σ (fuSolution u ρ σ) = Fu u ρ σ ∧
      ∀ M : Matrix ι ι ℂ, M = suppProj σ * M * suppProj σ → Lvar u ρ σ M = Fu u ρ σ →
        M = fuSolution u ρ σ) ∧
    ∀ (T K : Type) [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
      (α : Matrix T T ℂ), IsPosDefDensity α → ∀ ω : Matrix (T × K) (T × K) ℂ, IsDensity ω →
      infoPotential α ω =
        ∫ v in (1 : ℝ)..2, sSup {L : ℝ | ∃ M : Matrix (T × K) (T × K) ℂ,
          M = ((1 : Matrix T T ℂ) ⊗ₖ suppProj (ptraceL ω)) * M *
            ((1 : Matrix T T ℂ) ⊗ₖ suppProj (ptraceL ω)) ∧
          L = Lvar v ω (α ⊗ₖ ptraceL ω) M} := by sorry

end InfoPotentialQIC
