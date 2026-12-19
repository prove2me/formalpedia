-- Prove2me | Theorems.hex_5a.hex_59.Thm_ChoresWMMS_reduced_alpha_minimizer
-- name    : ChoresWMMS.reduced_alpha_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:32:46.57756+00:00
-- url     : https://prove2.me/theorems/5a595596-22b0-5191-af7e-40091024fa88
-- title:
--   Unique minimizer of $(1+x)e^{(2+\ln x)/x-1}$ solves $x^2=(1+x)(1+\ln x)$
-- statement:
--   The reduced one-variable function has a unique strict minimizer, characterized by eq. (32).
--
--   Along the critical curve $\rho=\exp\bigl(\tfrac{2+\ln x}{x}-1\bigr)$, $r=\rho x$, the source's objective $\alpha(\rho,r)$ equals
--   $$
--   h(x)=(1+x)\exp\Bigl(\frac{2+\ln x}{x}-1\Bigr),\qquad x>1 .
--   $$
--   There is a number $x^*$ with $2<x^*<3$ such that
--
--   1. $x^*$ solves eq. (32): $(x^*)^2=(1+x^*)(1+\ln x^*)$;
--   2. $x^*$ is the only solution of (32) in $(1,\infty)$;
--   3. $x^*$ is the unique strict minimizer of $h$ on $(1,\infty)$: $h(x^*)<h(x)$ for every $x>1$ with $x\ne x^*$.
--
--   This is the final optimization step in the source's proof of Lemma 4.1. Numerically $x^*\approx2.7411$, giving $\rho^*\approx1.10243$, $r^*=\rho^*x^*\approx3.02180$ and $\alpha^\star=h(x^*)\approx4.1242345$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Appendix 7, Proof of Lemma 4.1, p. 17: 'Express ρ = exp((2 + ln x)/x − 1) and minimize the remaining one-variable expression (1 + x) exp((2 + ln x)/x − 1). Its unique interior minimizer satisfies x² = (1 + x)(1 + ln x). (32)'

import Mathlib

namespace ChoresWMMS

theorem reduced_alpha_minimizer :
    ∃ xs : ℝ, 2 < xs ∧ xs < 3 ∧ xs ^ 2 = (1 + xs) * (1 + Real.log xs) ∧
      (∀ y : ℝ, 1 < y → y ^ 2 = (1 + y) * (1 + Real.log y) → y = xs) ∧
      ∀ x : ℝ, 1 < x → x ≠ xs →
        (1 + xs) * Real.exp ((2 + Real.log xs) / xs - 1) < (1 + x) * Real.exp ((2 + Real.log x) / x - 1) := by sorry

end ChoresWMMS
