-- Prove2me | Theorems.hex_b8.hex_59.Thm_JencovaRuskai_eq_52
-- name    : JencovaRuskai.eq_52
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:46.521579+00:00
-- url     : https://prove2.me/theorems/b8593f27-1611-5521-a992-fbc4e14a7279
-- title:
--   Eqs. (51)-(52): $\hat\Upsilon_{p,1}(K,\cdot)$ is well defined, subadditive and convex
-- statement:
--   Fix $K\in M_d$ and $p\in(0,2)$, and let $\hat\Upsilon_{p,1}(K,A)=\inf\{J_p(K,A,X)+\frac1p\operatorname{Tr}X: X>0\}$ (47). For positive definite $A$ the set under the infimum is bounded below (so $\hat\Upsilon_{p,1}(K,A)$ is a finite infimum, "well-defined for all $p\in(0,2)$"); for positive definite $A_1,A_2$,
--   $$\hat\Upsilon_{p,1}(K,A_1)+\hat\Upsilon_{p,1}(K,A_2)\ge\hat\Upsilon_{p,1}(K,A_1+A_2)\qquad(51)\text{-}(52);$$
--   and $\hat\Upsilon_{p,1}(K,\cdot)$ is convex on positive definite matrices.
--
--   Differences from the source:
--   - reading: (51)-(52) printed for two summands with their minimizers X_j, "which proves convexity" → subadditivity for two positive definite A_1, A_2 and convexity on positive definite matrices; reason: the minimizer formula (50) is not part of the claim (it need not be positive definite when K*A^pK is singular); the infimum gives the same inequality
--   - encoding: inf{…} "well-defined for all p ∈ (0, 2)" (p. 17) → a real ⨅ over positive definite X, with boundedness below asserted as a conjunct; reason: a real ⨅ of a set unbounded below is 0 in Lean; asserting BddBelow makes the value the true infimum
--   - reading: A in hat Υ_{p,1}(K, A) unqualified → A positive definite; reason: J_p(K, A, X) is defined for strictly positive A, X (p. 5)
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: J_p(K, A, B) defined by Eq. (6) → Jp p K A B, the explicit form Eq. (7); reason: Eq. (7) is the paper's own evaluation of (6) on positive definite pairs, for p ∈ (0, 2]
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Eqs. (51)-(52) (convexity of hat Upsilon), p. 17

import Mathlib
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
import Definitions.hex_e8.hex_ca.Def_JencovaRuskai_CarlenLieb

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Eqs. (51)-(52), p. 17 (PDF 42): convexity of `Υ̂_{p,1}(K, ·)`. Fix
`K ∈ M_d` and `p ∈ (0, 2)`, and let `Υ̂_{p,1}(K, A) = inf {J_p(K, A, X) + (1/p) Tr X : X > 0}` (47).
(0) For positive definite `A` the set under the infimum is bounded below (so `Υ̂` is a real
infimum); (1) `Υ̂_{p,1}(K, A_1 + A_2) ≤ Υ̂_{p,1}(K, A_1) + Υ̂_{p,1}(K, A_2)` (51)-(52);
(2) `Υ̂_{p,1}(K, ·)` is convex on positive definite matrices. -/
theorem eq_52 {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (K : Matrix n n ℂ) (p : ℝ) (hp0 : 0 < p)
    (hp2 : p < 2) :
    (∀ A : Matrix n n ℂ, A.PosDef →
      BddBelow (Set.range fun X : {X : Matrix n n ℂ // X.PosDef} =>
        Jp p K A X.1 + (Matrix.trace X.1).re / p)) ∧
    (∀ A₁ A₂ : Matrix n n ℂ, A₁.PosDef → A₂.PosDef →
      upsilonHat p K (A₁ + A₂) ≤ upsilonHat p K A₁ + upsilonHat p K A₂) ∧
    ConvexOn ℝ {A : Matrix n n ℂ | A.PosDef} (upsilonHat p K) := by sorry

end JencovaRuskai
