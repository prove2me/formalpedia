-- Prove2me | Theorems.hex_6f.hex_6f.Thm_STOC2027BoolCSP_Approximation_eq_15_mills_shift
-- name    : STOC2027BoolCSP.Approximation.eq_15_mills_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:36:56.313694+00:00
-- url     : https://prove2.me/theorems/6f6fd273-2a83-48a0-aaea-33daf7a3fb6c
-- title:
--   $h(z)=z+\phi(z)/\Phi(z)$ is positive and onto $(0,\infty)$
-- statement:
--   Let $\phi$ and $\Phi$ be the standard normal density and distribution function and put $\lambda(z)=\phi(z)/\Phi(z)$ and $h(z)=z+\lambda(z)$. Then
--
--   1. $h(z)>0$ for every real $z$, and
--   2. for every $b>0$ there is a real $z$ with $h(z)=b$.
--
--   Part 1 is the positivity assertion in (15): $h(z)$ is the conditional mean of $z-Z$ given $Z\le z$. Part 2 follows from (15) as well, since $h'=1-\lambda h>0$ and $h$ tends to $0$ at $-\infty$ and to $\infty$ at $+\infty$. Together they say that $z\mapsto h(z)$ parametrizes all test points $b\in(0,\infty)$ of Bakshi's bound (9), which is how Section 5.1 reparametrizes the variational problem.
--
--   **Formalization Note** $\Phi$ is Mathlib's `cdf (gaussianReal 0 1)` and $\phi$ is `phi = gaussianPDFReal 0 1`.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 5.1, printed p. 8, equation (15)

import Mathlib
import Definitions.hex_aa.hex_36.Def_STOC2027BoolCSP_Approximation_Gaussian

open MeasureTheory ProbabilityTheory

namespace STOC2027BoolCSP.Approximation

/-- Equation (15), printed p. 8: `h(z) = z + λ(z) > 0` with `λ = ϕ/Φ`, and `h` maps `ℝ` onto
`(0, ∞)` (it is continuous, strictly increasing, tends to `0` at `-∞` and to `∞` at `+∞`). -/
theorem eq_15_mills_shift :
    (∀ z : ℝ, 0 < z + phi z / cdf (gaussianReal 0 1) z) ∧
    ∀ b : ℝ, 0 < b → ∃ z : ℝ, z + phi z / cdf (gaussianReal 0 1) z = b := by sorry

end STOC2027BoolCSP.Approximation
