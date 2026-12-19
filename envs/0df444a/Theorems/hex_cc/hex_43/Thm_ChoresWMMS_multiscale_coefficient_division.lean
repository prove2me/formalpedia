-- Prove2me | Theorems.hex_cc.hex_43.Thm_ChoresWMMS_multiscale_coefficient_division
-- name    : ChoresWMMS.multiscale_coefficient_division
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:16:02.06359+00:00
-- url     : https://prove2.me/theorems/cc435010-81e5-51b5-bb13-b1d9465ace08
-- title:
--   From (17) to $P\le\beta(\rho,r)W$ (Theorem 4.8)
-- statement:
--   Final step of the multiscale fractional bound (proof of Theorem 4.8).
--
--   Let $1<\rho<r$, let $P$ and $W$ be reals (in the source, the total dual price and the weighted dual multiplier sum), and let $J\ge0$ (the endpoint term $J(r)$). Suppose inequality (17) holds:
--   $$
--   P\Big(\frac{1+\ln\rho}{\rho}-\frac1r\Big)+\frac{J}{r}\le W\Big(1+\ln\frac r\rho\Big).
--   $$
--   Then
--
--   1. the coefficient of $P$ is positive: $\dfrac{1+\ln\rho}{\rho}-\dfrac1r>0$;
--   2. $P\le\beta(\rho,r)\,W$, where
--   $$
--   \beta(\rho,r)=\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r}
--   $$
--   is the fractional factor of equation (16).
--
--   This is the concluding step of Theorem 4.8: discarding the nonnegative endpoint term in (17) gives the dual bound $P\le\beta W$, which by the dual feasibility criterion (Lemma 4.3) makes the assignment LP feasible with $\beta=\beta(\rho,r)$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Theorem 4.8, p. 9: 'Consequently, P((1 + ln ρ)/ρ − 1/r) + J(r)/r ≤ W(1 + ln(r/ρ)). (17) The coefficient of P is positive because r > ρ > 1. Discard the nonnegative endpoint term and apply Theorem 4.3 with α = α(ρ, r) given by Equation (16).'

import Mathlib

namespace ChoresWMMS

theorem multiscale_coefficient_division (ρ r P J W : ℝ) (hρ : 1 < ρ) (hr : ρ < r) (hJ : 0 ≤ J)
    (h17 : P * ((1 + Real.log ρ) / ρ - 1 / r) + J / r ≤ W * (1 + Real.log (r / ρ))) :
    0 < (1 + Real.log ρ) / ρ - 1 / r ∧
      P ≤ (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) * W := by sorry

end ChoresWMMS
