-- Prove2me | Theorems.hex_64.hex_02.Thm_LeblSCV_Shared_circleIntegral_differentiableOn_of_param
-- name    : LeblSCV.Shared.circleIntegral_differentiableOn_of_param
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:06:37.374086+00:00
-- url     : https://prove2.me/theorems/64027bd0-ff70-54d4-911b-21a290445229
-- title:
--   Holomorphic dependence of a circle integral on parameters
-- statement:
--   Let $E$ be a finite-dimensional complex normed space, $U\subseteq E$ an open set, $c\in\mathbb C$ and $R\in\mathbb R$. Let $F\colon E\times\mathbb C\to\mathbb C$ be a function such that
--
--   1. $F$ is continuous on $U\times\{\zeta : |\zeta-c|=|R|\}$, and
--   2. for every $\zeta$ with $|\zeta-c|=|R|$, the function $x\mapsto F(x,\zeta)$ is holomorphic on $U$.
--
--   Then the circle integral
--   $$x\longmapsto \oint_{|\zeta-c|=|R|} F(x,\zeta)\,d\zeta$$
--   is holomorphic on $U$.
--
--   This is the analytic tool behind the Cauchy-integral constructions with holomorphic parameters in Chapter 6 of Lebl's book: the quotient in the Weierstrass division theorem, the unit in the Weierstrass preparation theorem, and the power sums of the zeros of $z_n\mapsto f(z',z_n)$ are all integrals of this form, and their holomorphy in the parameters is exactly this statement.
--
--   **Formalization Note.** The integral is Mathlib's `circleIntegral` $\oint_{C(c,R)}$, taken over the circle of radius $|R|$ about $c$; holomorphic means complex (Fréchet) differentiable, `DifferentiableOn ℂ`, on the open set $U$.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/scv.pdf, Chapter 6, proofs of Theorem 6.2.3 (Weierstrass preparation, pp. 170-172) and Theorem 6.2.5 (Weierstrass division, p. 175): holomorphy in the parameters of Cauchy-type integrals.

import Mathlib

namespace LeblSCV.Shared

theorem circleIntegral_differentiableOn_of_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {c : ℂ} {R : ℝ}
    {F : E → ℂ → ℂ}
    (hcont : ContinuousOn (fun p : E × ℂ => F p.1 p.2) (U ×ˢ Metric.sphere c |R|))
    (hdiff : ∀ ζ ∈ Metric.sphere c |R|, DifferentiableOn ℂ (fun x => F x ζ) U) :
    DifferentiableOn ℂ (fun x => ∮ ζ in C(c, R), F x ζ) U := by sorry

end LeblSCV.Shared
