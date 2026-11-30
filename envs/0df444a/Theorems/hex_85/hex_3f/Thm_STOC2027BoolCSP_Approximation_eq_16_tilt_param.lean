-- Prove2me | Theorems.hex_85.hex_3f.Thm_STOC2027BoolCSP_Approximation_eq_16_tilt_param
-- name    : STOC2027BoolCSP.Approximation.eq_16_tilt_param
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:36:53.270633+00:00
-- url     : https://prove2.me/theorems/853f6d18-ce9c-50c2-9401-c24d4acd63a8
-- title:
--   Centered tilt at $b=h(z)$: $a(h(z))=\lambda(z)$, $F(h(z))=\lambda(z)^2/2+\log\Phi(z)$
-- statement:
--   Let $\phi$ and $\Phi$ be the standard normal density and distribution function, let $\lambda(z)=\phi(z)/\Phi(z)$ be the inverse Mills ratio and $h(z)=z+\lambda(z)$. For $b>0$ let $a(b)>0$ be the centered tilt of equation (8), i.e. the positive solution of $\int_{-\infty}^{b}x\,e^{a x}\phi(x)\,dx=0$, and $F(b)=\log\int_{-\infty}^{b}e^{a(b)x}\phi(x)\,dx$.
--
--   For every real $z$,
--   $$a\bigl(h(z)\bigr)=\lambda(z),\qquad F\bigl(h(z)\bigr)=\frac{\lambda(z)^2}{2}+\log\Phi(z).$$
--
--   This parametrization (completing the square in (8)) turns Bakshi's variational potential into an explicit function of the normal distribution function, and is the starting point of the scalar estimate of Section 5.
--
--   **Formalization Note** The tilt $a(b)$ is the definition `tilt` (a choice of a positive root of the centering integral `centering`); the statement includes the fact that this choice equals $\lambda(z)$ at $b=h(z)$, which needs the uniqueness of the positive root. $\Phi$ is Mathlib's `cdf (gaussianReal 0 1)`.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 5.1, printed p. 9, equation (16)

import Mathlib
import Definitions.hex_aa.hex_36.Def_STOC2027BoolCSP_Approximation_Gaussian

open MeasureTheory ProbabilityTheory

namespace STOC2027BoolCSP.Approximation

/-- Equation (16), printed p. 9: at `b = h(z) = z + λ(z)`, `λ = ϕ/Φ`, the centered tilt of (8) is
`a(b) = λ(z)` and `F(h(z)) = λ(z)²/2 + log Φ(z)`. -/
theorem eq_16_tilt_param (z : ℝ) :
    tilt (z + phi z / cdf (gaussianReal 0 1) z) = phi z / cdf (gaussianReal 0 1) z ∧
    Fpot (z + phi z / cdf (gaussianReal 0 1) z) =
      (phi z / cdf (gaussianReal 0 1) z) ^ 2 / 2 + Real.log (cdf (gaussianReal 0 1) z) := by sorry

end STOC2027BoolCSP.Approximation
