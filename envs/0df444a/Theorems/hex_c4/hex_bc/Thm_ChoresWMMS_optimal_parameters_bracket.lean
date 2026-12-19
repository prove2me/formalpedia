-- Prove2me | Theorems.hex_c4.hex_bc.Thm_ChoresWMMS_optimal_parameters_bracket
-- name    : ChoresWMMS.optimal_parameters_bracket
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:53:50.335879+00:00
-- url     : https://prove2.me/theorems/c4bcd616-2958-5fc6-9f36-2a98fb33cd72
-- title:
--   Optimal parameters: $1.1<\rho^*<1.11$ and $3.01<r^*<3.05$
-- statement:
--   Numerical location of the optimal parameters $(\rho^*,r^*)$.
--
--   Let $x>1$ solve eq. (32), $x^2=(1+x)(1+\ln x)$, and put
--   $$
--   \rho=\exp\Bigl(\frac{2+\ln x}{x}-1\Bigr),\qquad r=\rho x .
--   $$
--   Then
--
--   1. $1.1<\rho<1.11$;
--   2. $3.01<r<3.05$;
--   3. $(\rho,x)$ lies on the critical curve: $x(1+\ln\rho)=2+\ln x$.
--
--   These are the parameters of the minimizer of $\alpha(\rho,r)$ in the proof of Lemma 4.1. The source reports $\rho^*\approx1.1024341$ and $r^*\approx3.0218004$. At the optimum the two losses of the guarantee are the rounding loss $\rho^*\approx1.10$ and the fractional bound $\beta(\rho^*,r^*)=r^*\approx3.02$ (Section 6).
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Appendix 7, Proof of Lemma 4.1, p. 17: 'Express ρ = exp((2 + ln x)/x − 1) ... x² = (1 + x)(1 + ln x) (32). This gives the numerical parameter values ρ∗ ≈ 1.1024340960285306, r∗ ≈ 3.0218004310998404'; Section 6, p. 14.

import Mathlib

namespace ChoresWMMS

theorem optimal_parameters_bracket (x : ℝ) (hx : 1 < x) (h : x ^ 2 = (1 + x) * (1 + Real.log x)) :
    1.1 < Real.exp ((2 + Real.log x) / x - 1) ∧ Real.exp ((2 + Real.log x) / x - 1) < 1.11 ∧
      3.01 < Real.exp ((2 + Real.log x) / x - 1) * x ∧
      Real.exp ((2 + Real.log x) / x - 1) * x < 3.05 ∧
      x * (1 + Real.log (Real.exp ((2 + Real.log x) / x - 1))) = 2 + Real.log x := by sorry

end ChoresWMMS
