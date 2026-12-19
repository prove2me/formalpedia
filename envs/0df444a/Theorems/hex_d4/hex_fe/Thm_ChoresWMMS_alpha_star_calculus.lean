-- Prove2me | Theorems.hex_d4.hex_fe.Thm_ChoresWMMS_alpha_star_calculus
-- name    : ChoresWMMS.alpha_star_calculus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:25:20.269091+00:00
-- url     : https://prove2.me/theorems/d4fe3b1f-c014-52c8-a95a-71616aa75acd
-- title:
--   Calculus for $\alpha^\star$: eq. (31), critical curve, and $x^2=(1+x)(1+\ln x)$
-- statement:
--   The calculus behind the computation of $\alpha^\star$.
--
--   For $1<\rho<r$ let $\beta(\rho,r)=\dfrac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}$ and $\alpha(\rho,r)=\rho+\beta(\rho,r)$. Substitute $r=\rho x$ with $x>1$ and write $\ell=1+\ln\rho$. Then:
--
--   1. (eq. (31)) For all $\rho>1$, $x>1$,
--   $$
--   \alpha(\rho,\rho x)=\rho\left(1+\frac{x(1+\ln x)}{\ell x-1}\right).
--   $$
--   2. (derivative sign) The fractional term $g_\rho(x)=\dfrac{x(1+\ln x)}{\ell x-1}$ is differentiable at every $x>1$, with
--   $$
--   g_\rho'(x)=\frac{x(1+\ln\rho)-2-\ln x}{(\ell x-1)^2},
--   $$
--   so its derivative has the sign of $x(1+\ln\rho)-2-\ln x$.
--   3. (critical point) If $x(1+\ln\rho)=2+\ln x$, then $\beta(\rho,\rho x)=\rho x$.
--   4. (reduced function) For $x>0$ let $h(x)=(1+x)\exp\bigl(\tfrac{2+\ln x}{x}-1\bigr)$, the value $\rho(1+x)$ of $\alpha$ along the critical curve $\rho=\exp\bigl(\tfrac{2+\ln x}{x}-1\bigr)$. Then
--   $$
--   h'(x)=h(x)\left(\frac1{1+x}-\frac{1+\ln x}{x^2}\right).
--   $$
--   5. (eq. (32)) For $x>0$ the bracket vanishes if and only if $x^2=(1+x)(1+\ln x)$.
--
--   These are the analytic steps of the source's proof of Lemma 4.1, which locates the minimizer $(\rho^*,r^*)\approx(1.10243,\,3.02180)$ and $\alpha^\star\approx4.1242345$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Appendix 7, Proof of Lemma 4.1, p. 17: eq. (31) α(ρ, ρx) = ρ(1 + x(1 + ln x)/(ℓx − 1)), the sign of the derivative x(1 + ln ρ) − 2 − ln x, the critical identity β(ρ, ρx) = ρx, the reduced function (1 + x)exp((2 + ln x)/x − 1), and eq. (32) x² = (1 + x)(1 + ln x).

import Mathlib

namespace ChoresWMMS

theorem alpha_star_calculus :
    (∀ ρ x : ℝ, 1 < ρ → 1 < x →
      ρ + (1 + Real.log (ρ * x / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * x)) =
        ρ * (1 + x * (1 + Real.log x) / ((1 + Real.log ρ) * x - 1))) ∧
    (∀ ρ x : ℝ, 1 < ρ → 1 < x →
      HasDerivAt (fun y => y * (1 + Real.log y) / ((1 + Real.log ρ) * y - 1))
        (((1 + Real.log ρ) * x - 2 - Real.log x) / ((1 + Real.log ρ) * x - 1) ^ 2) x) ∧
    (∀ ρ x : ℝ, 1 < ρ → 1 < x → x * (1 + Real.log ρ) = 2 + Real.log x →
      (1 + Real.log (ρ * x / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * x)) = ρ * x) ∧
    (∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => (1 + y) * Real.exp ((2 + Real.log y) / y - 1))
        ((1 + x) * Real.exp ((2 + Real.log x) / x - 1) * (1 / (1 + x) - (1 + Real.log x) / x ^ 2)) x) ∧
    (∀ x : ℝ, 0 < x →
      (1 / (1 + x) - (1 + Real.log x) / x ^ 2 = 0 ↔ x ^ 2 = (1 + x) * (1 + Real.log x))) := by sorry

end ChoresWMMS
