-- Prove2me | Theorems.hex_d4.hex_99.Thm_ProbabilityTheory_IndepFun_integral_comp_eq_integral_integral
-- name    : ProbabilityTheory.IndepFun.integral_comp_eq_integral_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:19:29.009682+00:00
-- url     : https://prove2.me/theorems/d499f9e4-bdaf-50a3-baa7-9471898f055c
-- title:
--   Freezing lemma: $\mathbb E[g(X,Y)]=\mathbb E[\,\mathbb E[g(x,Y)]_{x=X}]$ for independent $X$, $Y$
-- statement:
--   Let $X:\Omega\to E$ and $Y:\Omega\to F$ be measurable and independent random variables on a probability space $(\Omega,\mathcal F,P)$, and let $g:E\times F\to\mathbb R$ be measurable with $g(X,Y)$ integrable. Then the function $\omega\mapsto \int_\Omega g(X(\omega),Y(\omega'))\,P(d\omega')$ is integrable and
--
--   $$\mathbb E\big[g(X,Y)\big]=\int_\Omega\Big(\int_\Omega g\big(X(\omega),Y(\omega')\big)\,P(d\omega')\Big)P(d\omega).$$
--
--   In words: when $X$ and $Y$ are independent, one may compute $\mathbb E[g(X,Y)]$ by first freezing $X=x$, averaging over $Y$, and then averaging over $X$. This is the integrated form of the conditional-expectation identity $\mathbb E[g(X,Y)\mid X]=\varphi(X)$ with $\varphi(x)=\mathbb E[g(x,Y)]$, and it is the step that turns the Markov property of an Euler scheme into covariance bounds.
-- source:
--   Standard consequence of Fubini's theorem for the product law of independent random variables ('freezing lemma'). Used in Egéa–Panloup, arXiv:2109.07753v2, p. 24, proof of Lemma 3.2, and p. 25, proof of Proposition 3.3.

import Mathlib

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

theorem IndepFun.integral_comp_eq_integral_integral {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {Y : Ω → F} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    {g : E × F → ℝ} (hg : Measurable g) (hint : Integrable (fun ω => g (X ω, Y ω)) P) :
    Integrable (fun ω => ∫ ω', g (X ω, Y ω') ∂P) P ∧
      ∫ ω, g (X ω, Y ω) ∂P = ∫ ω, (∫ ω', g (X ω, Y ω') ∂P) ∂P := by sorry

end ProbabilityTheory
