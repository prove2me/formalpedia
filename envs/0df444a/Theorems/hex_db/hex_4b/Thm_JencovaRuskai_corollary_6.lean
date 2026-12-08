-- Prove2me | Theorems.hex_db.hex_4b.Thm_JencovaRuskai_corollary_6
-- name    : JencovaRuskai.corollary_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:43.248488+00:00
-- url     : https://prove2.me/theorems/db4b61a3-e81b-5bdd-947c-3d4fd6ee57c0
-- title:
--   Corollary 6: joint convexity of $\operatorname{Tr}K^*A^pKB^{1-r}$ for $1<r\le p\le2$, strict for $r<p$ and $K$ invertible
-- statement:
--   Fix $K\in M_d$. (1) For $1<r\le p\le2$ the function $(A,B)\mapsto\operatorname{Tr}K^*A^pKB^{1-r}$ is jointly convex on pairs of positive definite matrices. (2) For $1<r<p\le2$ and $K$ invertible the convexity is strict: for positive definite $A_1,A_2,B_1,B_2$ with $(A_1,B_1)\ne(A_2,B_2)$ and $\lambda\in(0,1)$,
--   $$\operatorname{Tr}K^*A^pKB^{1-r}<\lambda\operatorname{Tr}K^*A_1^pKB_1^{1-r}+(1-\lambda)\operatorname{Tr}K^*A_2^pKB_2^{1-r},$$
--   $A=\lambda A_1+(1-\lambda)A_2$, $B=\lambda B_1+(1-\lambda)B_2$.
--
--   Differences from the source:
--   - encoding: "strict unless B_1 = B_2 and A_1 = A_2" → strict inequality for every λ ∈ (0, 1) whenever (A_1, B_1) ≠ (A_2, B_2); reason: the meaning of strict joint convexity
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: jointly convex (concave) in A, B → ConvexOn ℝ (ConcaveOn ℝ) on the convex set of pairs of positive definite matrices; reason: the standing meaning of joint convexity (Section 1.2, p. 4)
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Corollary 6, p. 9

import Mathlib
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Corollary 6, p. 9 (PDF 34). Fix `K ∈ M_d`. (1) For `1 < r ≤ p ≤ 2`,
`(A, B) ↦ Tr K* A^p K B^{1−r}` is jointly convex on pairs of positive definite matrices.
(2) For `1 < r < p ≤ 2` and `K` invertible the convexity is strict: for positive definite
`A_1, A_2, B_1, B_2` with `(A_1, B_1) ≠ (A_2, B_2)` and `λ ∈ (0, 1)`,
`Tr K*A^pKB^{1−r} < λ Tr K*A_1^pKB_1^{1−r} + (1−λ) Tr K*A_2^pKB_2^{1−r}` with `A = λA_1 + (1−λ)A_2`,
`B = λB_1 + (1−λ)B_2`. Traces are real (real parts taken). -/
theorem corollary_6 {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (K : Matrix n n ℂ) :
    (∀ r p : ℝ, 1 < r → r ≤ p → p ≤ 2 →
      ConvexOn ℝ {x : Matrix n n ℂ × Matrix n n ℂ | x.1.PosDef ∧ x.2.PosDef}
        (fun x => (Matrix.trace (Kᴴ * mpow x.1 p * K * mpow x.2 (1 - r))).re)) ∧
    (∀ r p : ℝ, 1 < r → r < p → p ≤ 2 → IsUnit K →
      ∀ A₁ A₂ B₁ B₂ : Matrix n n ℂ, A₁.PosDef → A₂.PosDef → B₁.PosDef → B₂.PosDef →
        (A₁, B₁) ≠ (A₂, B₂) → ∀ μ : ℝ, 0 < μ → μ < 1 →
          (Matrix.trace (Kᴴ * mpow (μ • A₁ + (1 - μ) • A₂) p * K *
              mpow (μ • B₁ + (1 - μ) • B₂) (1 - r))).re <
            μ * (Matrix.trace (Kᴴ * mpow A₁ p * K * mpow B₁ (1 - r))).re +
              (1 - μ) * (Matrix.trace (Kᴴ * mpow A₂ p * K * mpow B₂ (1 - r))).re) := by sorry

end JencovaRuskai
