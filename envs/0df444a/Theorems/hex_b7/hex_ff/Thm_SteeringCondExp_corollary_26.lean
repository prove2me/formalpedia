-- Prove2me | Theorems.hex_b7.hex_ff.Thm_SteeringCondExp_corollary_26
-- name    : SteeringCondExp.corollary_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:11.95749+00:00
-- url     : https://prove2.me/theorems/b7ffe354-1de6-58b8-ab79-4b387b36cbc9
-- title:
--   Corollary 26 — Kadison–Schwarz for finite spectral sums
-- statement:
--   Let $\varphi:N\to M$ be a unital positive map between JB-algebras, $e_1,\dots,e_n\in N$ orthogonal projections ($e_i\circ e_i=e_i$, $e_i\circ e_j=0$ for $i\ne j$) with $\sum_ie_i=1$, $\lambda_i\in\mathbb R$ and $a=\sum_i\lambda_ie_i$. Then $\varphi(a)^2\le\varphi(a^2)$.
--
--   Differences from the source:
--   - encoding: x ≥ 0 in a JB-algebra (σ(x) ⊂ [0, ∞) in C(x)) → x = y ∘ y for some y (in N₀ for positivity in N₀); reason: in a JB-algebra the positive cone is exactly the set of squares [58, 3.3]; no instance changes
--   - reading: orthogonal projections e_1, …, e_n → e_i ∘ e_i = e_i and e_i ∘ e_j = 0 for i ≠ j; reason: orthogonality of projections in a JB-algebra is e_i ∘ e_j = 0
-- source:
--   arXiv:2608.10783v1, Corollary 26, p. 21 (PDF page 21)

import Mathlib
import Definitions.hex_71.hex_b0.Def_SteeringCondExp_JBAlgebra

open SteeringCondExp.JB SteeringCondExp.JB.JBAlgebra

namespace SteeringCondExp

/-- Corollary 26 (arXiv:2608.10783v1, p. 21): let `φ : N → M` be a unital positive map between
JB-algebras, `e_1, …, e_n ∈ N` orthogonal projections with `Σ_i e_i = 1`, `λ_i ∈ ℝ` and
`a = Σ_i λ_i e_i`. Then `φ(a)² ≤ φ(a²)`. No continuity of `φ` is assumed. -/
theorem corollary_26 {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [JBAlgebra N] {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    [JBAlgebra M] (φ : N →ₗ[ℝ] M) (hφu : IsUnitalMap φ) (hφp : IsPositiveMap φ)
    (n : ℕ) (e : Fin n → N) (he : ∀ i, IsProj (e i)) (horth : ∀ i j, i ≠ j → jbmul (e i) (e j) = 0)
    (hsum : ∑ i, e i = jbone) (lam : Fin n → ℝ) :
    Le (jbmul (φ (∑ i, lam i • e i)) (φ (∑ i, lam i • e i)))
      (φ (jbmul (∑ i, lam i • e i) (∑ i, lam i • e i))) := by sorry

end SteeringCondExp
