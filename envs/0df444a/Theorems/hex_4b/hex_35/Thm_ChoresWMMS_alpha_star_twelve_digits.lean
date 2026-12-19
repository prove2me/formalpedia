-- Prove2me | Theorems.hex_4b.hex_35.Thm_ChoresWMMS_alpha_star_twelve_digits
-- name    : ChoresWMMS.alpha_star_twelve_digits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:13:51.934713+00:00
-- url     : https://prove2.me/theorems/4b35095e-7119-500b-b188-8508cb118bb7
-- title:
--   $4.124234527128<\alpha^\star<4.124234527129$ (Lemma 4.1)
-- statement:
--   The universal factor $\alpha^\star$ to twelve decimal places (Lemma 4.1).
--
--   Let
--   $$
--   \alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r},\qquad \Omega=\{(\rho,r)\in\mathbb R^2:1<\rho<r\},\qquad \alpha^\star=\inf_{(\rho,r)\in\Omega}\alpha(\rho,r).
--   $$
--   Then
--   $$
--   4.124234527128<\alpha^\star<4.124234527129 .
--   $$
--
--   Lemma 4.1 of the source states $\alpha^\star=4.124234527128370976\ldots$. The existing formalization [alpha_star_value](p2m:theorem/5a6b0379-186c-5406-b1e2-e59d07d67080) certifies nine digits; this statement certifies twelve. The infimum is attained at $(\rho^\star,r^\star)$ with $r^\star=\rho^\star x^\star$, where $x^\star\approx2.741025918906$ solves $x^2=(1+x)(1+\ln x)$ (equation (32)) and $\alpha^\star=(1+x^\star)\exp\!\big(1/(x^\star(1+x^\star))\big)$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Lemma 4.1, p. 4: 'α* = 4.124234527128370976 . . .'; definition (3) of α(ρ, r) and Ω, p. 4; Appendix, proof of Lemma 4.1, eq. (32), p. 17.

import Mathlib

namespace ChoresWMMS

theorem alpha_star_twelve_digits :
    (4.124234527128 : ℝ) <
      sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) ∧
    sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) < 4.124234527129 := by sorry

end ChoresWMMS
