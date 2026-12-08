-- Prove2me | Theorems.hex_73.hex_48.Thm_HarrowNielsenRobust_theorem_8
-- name    : HarrowNielsenRobust.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:16.722324+00:00
-- url     : https://prove2.me/theorems/7348cfd7-55c2-5a45-bdb3-6b32f4c3cbee
-- title:
--   Theorem 8 (corrected: the "only if" fails at $p=0$) — when $\rho=p\sigma+(1-p)\tau$ for a density matrix $\tau$
-- statement:
--   Let $\rho,\sigma$ be density matrices and $0\le p\le1$. There is a density matrix $\tau$ with $\rho=p\sigma+(1-p)\tau$ if and only if $p=0$, or the support of $\sigma$ is contained in the support of $\rho$ and $p\le1/\lambda_1(\rho^{-1}\sigma)$ (Eq. (85); $\lambda_1$ the largest eigenvalue, the inverse a generalized inverse).
--
--   Differences from the source:
--   - correction: for 0 ≤ p ≤ 1: ∃ τ ↔ supp σ ⊆ supp ρ ∧ p ≤ 1/λ_1(ρ^{-1}σ) → for 0 ≤ p ≤ 1: ∃ τ ↔ (p = 0 ∨ (supp σ ⊆ supp ρ ∧ p λ_1 ≤ 1)); reason: at p = 0 the left side holds with τ = ρ but the support condition can fail (ρ = |0⟩⟨0|, σ = |1⟩⟨1|); the proof's first step "the support of σ … must be contained within the support of ρ" uses p > 0
--   - encoding: p ≤ 1/λ_1(ρ^{-1}σ), generalized inverse → p * lamRel ρ σ ≤ 1, lamRel ρ σ = λ_max(ρ^{-1/2}σρ^{-1/2}); reason: ρ^{-1}σ and ρ^{-1/2}σρ^{-1/2} have the same nonzero spectrum; λ_1 > 0 under the support condition
-- source:
--   arXiv:quant-ph/0301108v1, Theorem 8, p. 13

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Theorem 8, arXiv:quant-ph/0301108v1, p. 13 (corrected at `p = 0`). Let `ρ`, `σ` be density
matrices and `0 ≤ p ≤ 1`. There is a density matrix `τ` with `ρ = pσ + (1 − p)τ` if and only if
`p = 0`, or the support of `σ` is contained in the support of `ρ` and `p ≤ 1/λ_1(ρ^{-1} σ)`
(generalized inverse; written `p · λ_1 ≤ 1`). -/
theorem theorem_8 {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∃ τ : Matrix n n ℂ, IsDensity τ ∧ ρ = ((p : ℝ) : ℂ) • σ + ((1 - p : ℝ) : ℂ) • τ) ↔
      (p = 0 ∨ (support σ ≤ support ρ ∧ p * lamRel ρ σ ≤ 1)) := by sorry

end HarrowNielsenRobust
