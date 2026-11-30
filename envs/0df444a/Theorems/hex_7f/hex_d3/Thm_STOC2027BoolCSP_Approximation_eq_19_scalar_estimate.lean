-- Prove2me | Theorems.hex_7f.hex_d3.Thm_STOC2027BoolCSP_Approximation_eq_19_scalar_estimate
-- name    : STOC2027BoolCSP.Approximation.eq_19_scalar_estimate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:37:00.800728+00:00
-- url     : https://prove2.me/theorems/7fd3314e-3ab5-512d-9d4a-39043cdf2616
-- title:
--   Scalar estimate (19): $D_m(t)\ge0$ for $m\ge6$, $0<t\le m$
-- statement:
--   Let $\phi$ and $\Phi$ be the standard normal density and distribution function, $\lambda(z)=\phi(z)/\Phi(z)$ and $h(z)=z+\lambda(z)$. Let $m\ge6$ be an integer and $0<t\le m$, and put
--   $$A=1+\frac{\pi}{m}(t-1)>0.$$
--   Then some test point $z\in\mathbb R$ satisfies
--   $$m\Bigl(\log\bigl(2\Phi(z)\bigr)+\frac{\lambda(z)^2}{2}-\frac{h(z)^2}{2A}\Bigr)\ \ge\ \log t .$$
--
--   This is the scalar inequality (19) behind Lemma 5.1. In the source the optimal $z$ solves $h(z)=A\lambda(z)$, where the bracket becomes $L(z)=\log(2\Phi(z))-\tfrac12 z\lambda(z)$, and (19) is the statement $D_m(t)=mL(z(t))-\log t\ge0$ on $(0,m]$, proved in Sections 5.2–5.4 (the interval below one, the reduction of the interval above one to its endpoints, and the rational endpoint certificate at $z_0=1/2$). With $t=mq$ and $A=m\eta$ it gives $\log\Pr(Y\ge0)\ge\log(mq)-m\log 2$ through (14).
--
--   **Formalization Note** The statement asserts the existence of a good test point rather than naming the stationary point; $\Phi$ is Mathlib's `cdf (gaussianReal 0 1)`.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Sections 5.1-5.4, printed pp. 8-11, equations (14), (16)-(19), (23)-(27)

import Mathlib
import Definitions.hex_aa.hex_36.Def_STOC2027BoolCSP_Approximation_Gaussian

open MeasureTheory ProbabilityTheory

namespace STOC2027BoolCSP.Approximation

/-- Equation (19), printed p. 9 (Sections 5.1–5.4): for every integer `m ≥ 6` and `0 < t ≤ m`,
with `A = 1 + (π/m)(t − 1)`, some test point `z` (with `λ = ϕ/Φ`, `h = z + λ`) satisfies
`m (log(2Φ(z)) + λ(z)²/2 − h(z)²/(2A)) ≥ log t`. -/
theorem eq_19_scalar_estimate (m : ℕ) (hm : 6 ≤ m) (t : ℝ) (ht0 : 0 < t) (htm : t ≤ m) :
    ∃ z : ℝ, Real.log t ≤
      (m : ℝ) * (Real.log (2 * cdf (gaussianReal 0 1) z) +
        (phi z / cdf (gaussianReal 0 1) z) ^ 2 / 2 -
        (z + phi z / cdf (gaussianReal 0 1) z) ^ 2 /
          (2 * (1 + Real.pi / m * (t - 1)))) := by sorry

end STOC2027BoolCSP.Approximation
