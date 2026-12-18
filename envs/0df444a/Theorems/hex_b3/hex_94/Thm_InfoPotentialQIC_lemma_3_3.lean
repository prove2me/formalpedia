-- Prove2me | Theorems.hex_b3.hex_94.Thm_InfoPotentialQIC_lemma_3_3
-- name    : InfoPotentialQIC.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:21.620241+00:00
-- url     : https://prove2.me/theorems/b394cb53-f976-5dcf-8002-5ac7a30edbdd
-- title:
--   Lemma 3.3 — the partial-trace gap of $F_u$ is a nonnegative quadratic form; $V$ is monotone
-- statement:
--   Let $\rho,\sigma$ be positive semidefinite on $H\otimes C$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, $\rho^-=\operatorname{Tr}_C\rho$, $\sigma^-=\operatorname{Tr}_C\sigma$ and $u>0$. Let $M_u$ and $N^-_u$ be the zero-extended optimizers for $(\rho,\sigma)$ and $(\rho^-,\sigma^-)$, $N_u=N^-_u\otimes I_C$ and $R_u=M_u-N_u$. Then
--   $$F_u(\rho,\sigma)-F_u(\rho^-,\sigma^-)=\operatorname{Tr}(\rho R_uR_u^\dagger)+u\operatorname{Tr}(\sigma R_u^\dagger R_u)\ge0.$$
--   Consequently, for every positive definite density operator $\alpha_T$ and every state $\omega_{TKC}$, $V(\omega_{TKC},T,KC)\ge V(\omega_{TK},T,K)$.
--
--   Differences from the source:
--   - encoding: Tr(ρRR†), u Tr(σR†R) → real parts of the traces; reason: both traces are real and nonnegative for positive semidefinite ρ, σ
--   - encoding: 'for every state ω_TKC' with the potential's fixed positive definite reference α_T → ∀ positive definite density α on T, ∀ density ω on T ⊗ (K ⊗ C); reason: Definition 3.1 fixes an arbitrary positive definite α_T; same instances
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 3.3, p. 11

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 3.3, p. 11. Let `ρ, σ` be positive semidefinite on
`H ⊗ C` with `supp ρ ⊆ supp σ`, `ρ⁻ = Tr_C ρ`, `σ⁻ = Tr_C σ`, `u > 0`; let `M_u`, `N⁻_u` be the
(zero-extended) optimizers for `(ρ, σ)` and `(ρ⁻, σ⁻)`, `N_u = N⁻_u ⊗ I_C`, `R_u = M_u − N_u`. Then
`F_u(ρ, σ) − F_u(ρ⁻, σ⁻) = Tr(ρ R_u R_u†) + u Tr(σ R_u† R_u) ≥ 0`. Consequently, for every state
`ω_TKC`, `V(ω_TKC, T, KC) ≥ V(ω_TK, T, K)`. -/
theorem lemma_3_3 {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] (u : ℝ)
    (hu : 0 < u) (ρ σ : Matrix (I × C) (I × C) ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : SuppLE ρ σ) :
    (Fu u ρ σ - Fu u (ptraceR ρ) (ptraceR σ) =
        (Matrix.trace (ρ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ)) * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ))ᴴ)).re +
          u * (Matrix.trace (σ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ))ᴴ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ)))).re ∧
      0 ≤ (Matrix.trace (ρ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ)) * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ))ᴴ)).re +
          u * (Matrix.trace (σ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ))ᴴ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ)))).re) ∧
    ∀ (T K C' : Type) [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K] [Fintype C']
      [DecidableEq C'] (α : Matrix T T ℂ), IsPosDefDensity α →
      ∀ ω : Matrix (T × (K × C')) (T × (K × C')) ℂ, IsDensity ω →
        infoPotential α (traceC ω) ≤ infoPotential α ω := by sorry

end InfoPotentialQIC
