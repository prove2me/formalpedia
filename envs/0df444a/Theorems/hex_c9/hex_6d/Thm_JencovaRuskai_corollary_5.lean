-- Prove2me | Theorems.hex_c9.hex_6d.Thm_JencovaRuskai_corollary_5
-- name    : JencovaRuskai.corollary_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:44.554478+00:00
-- url     : https://prove2.me/theorems/c96d2310-0d62-57c7-892e-d9b8fab27d9c
-- title:
--   Corollary 5 (corrected: strictness needs $p,r>0$): joint concavity of $\operatorname{Tr}K^*A^pKB^r$ for $p,r\ge0$, $p+r\le1$, strict for $p+r<1$ and $K$ invertible
-- statement:
--   Fix $K\in M_d$. (1) For $p,r\ge0$ with $p+r\le1$ the function $(A,B)\mapsto\operatorname{Tr}K^*A^pKB^r$ is jointly concave on pairs of positive definite matrices. (2) For $p,r>0$ with $p+r<1$ and $K$ invertible the concavity is strict: for positive definite $A_1,A_2,B_1,B_2$ with $(A_1,B_1)\ne(A_2,B_2)$ and $\lambda\in(0,1)$,
--   $$\lambda\operatorname{Tr}K^*A_1^pKB_1^r+(1-\lambda)\operatorname{Tr}K^*A_2^pKB_2^r<\operatorname{Tr}K^*A^pKB^r,\quad A=\lambda A_1+(1-\lambda)A_2,\ B=\lambda B_1+(1-\lambda)B_2.$$
--
--   Differences from the source:
--   - correction: strictness "when p + r < 1 and K is invertible" with p, r ≥ 0 → strictness for p > 0 and r > 0 with p + r < 1; reason: at p = 0 the function Tr K*KB^r does not depend on A (A_1 ≠ A_2, B_1 = B_2 gives equality); at r = 0 it does not depend on B. The proof writes s = r/(1 − p) ∈ (0, 1) and uses p ∈ (0, 1), i.e. assumes p, r > 0. Excluded cases: p = 0 or r = 0
--   - reading: "the convexity is strict" → the concavity is strict; reason: the function is concave (first sentence); notation slip
--   - encoding: "strict unless B_1 = B_2 and A_1 = A_2" → strict inequality for every λ ∈ (0, 1) whenever (A_1, B_1) ≠ (A_2, B_2); reason: the meaning of strict joint concavity
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: jointly convex (concave) in A, B → ConvexOn ℝ (ConcaveOn ℝ) on the convex set of pairs of positive definite matrices; reason: the standing meaning of joint convexity (Section 1.2, p. 4)
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Corollary 5, p. 8

import Mathlib
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Corollary 5, p. 8 (PDF 33), strictness clause corrected to `p, r > 0`.
Fix `K ∈ M_d`. (1) For `p, r ≥ 0` with `p + r ≤ 1`, `(A, B) ↦ Tr K* A^p K B^r` is jointly concave
on pairs of positive definite matrices. (2) For `p, r > 0` with `p + r < 1` and `K` invertible,
the concavity is strict: for positive definite `A_1, A_2, B_1, B_2` with
`(A_1, B_1) ≠ (A_2, B_2)` and `λ ∈ (0, 1)`,
`λ Tr K*A_1^pKB_1^r + (1−λ) Tr K*A_2^pKB_2^r < Tr K*A^pKB^r` with `A = λA_1 + (1−λ)A_2`,
`B = λB_1 + (1−λ)B_2`. Traces are real (real parts taken). -/
theorem corollary_5 {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (K : Matrix n n ℂ) :
    (∀ p r : ℝ, 0 ≤ p → 0 ≤ r → p + r ≤ 1 →
      ConcaveOn ℝ {x : Matrix n n ℂ × Matrix n n ℂ | x.1.PosDef ∧ x.2.PosDef}
        (fun x => (Matrix.trace (Kᴴ * mpow x.1 p * K * mpow x.2 r)).re)) ∧
    (∀ p r : ℝ, 0 < p → 0 < r → p + r < 1 → IsUnit K →
      ∀ A₁ A₂ B₁ B₂ : Matrix n n ℂ, A₁.PosDef → A₂.PosDef → B₁.PosDef → B₂.PosDef →
        (A₁, B₁) ≠ (A₂, B₂) → ∀ μ : ℝ, 0 < μ → μ < 1 →
          μ * (Matrix.trace (Kᴴ * mpow A₁ p * K * mpow B₁ r)).re +
              (1 - μ) * (Matrix.trace (Kᴴ * mpow A₂ p * K * mpow B₂ r)).re <
            (Matrix.trace (Kᴴ * mpow (μ • A₁ + (1 - μ) • A₂) p * K *
              mpow (μ • B₁ + (1 - μ) • B₂) r)).re) := by sorry

end JencovaRuskai
