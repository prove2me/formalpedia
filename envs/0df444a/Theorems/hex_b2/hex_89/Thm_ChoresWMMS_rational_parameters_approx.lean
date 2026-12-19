-- Prove2me | Theorems.hex_b2.hex_89.Thm_ChoresWMMS_rational_parameters_approx
-- name    : ChoresWMMS.rational_parameters_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:18:38.030527+00:00
-- url     : https://prove2.me/theorems/b289892b-7ad3-51a2-a4e7-f37475f1355b
-- title:
--   Rational $\rho,r,\hat\beta,\delta$ with $(\hat\beta+\rho)(1+\delta)<\alpha^\star+\varepsilon$
-- statement:
--   Rational parameters approach the optimal constant $\alpha^\star$.
--
--   For $1<\rho<r$ let
--   $$
--   \beta(\rho,r)=\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r},\qquad \alpha(\rho,r)=\rho+\beta(\rho,r),\qquad \alpha^\star=\inf_{1<\rho<r}\alpha(\rho,r).
--   $$
--   Then for every $\varepsilon>0$ there are **rational** numbers $\rho,r,\hat\beta,\delta$ with
--   $$
--   1<\rho<r,\qquad \hat\beta>\beta(\rho,r),\qquad \delta>0,\qquad (\hat\beta+\rho)(1+\delta)<\alpha^\star+\varepsilon .
--   $$
--
--   In the source the polynomial-time algorithm works only with rational data. It picks rational $\rho,r$, a rational LP budget $\hat\beta>\beta(\rho,r)$ and a share-approximation accuracy $\delta$, and guarantees the factor $(\hat\beta+\rho)(1+\delta)$ (eq. (19)). This lemma is the step "nearby rational parameters and sufficiently small fixed errors prove the $(\alpha^\star+\varepsilon)$ assertion": the algorithmic guarantee can be pushed arbitrarily close to $\alpha^\star\approx 4.1242$.
--
--   **Formalization Note** $\alpha^\star$ is written as the `sInf` of the image of the open region $\{(\rho,r):1<\rho<r\}$ under $\alpha$; the rationals are coerced to $\mathbb R$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 4.4, p. 10: 'Choose rational ρ, r and a rational β̂ > β(ρ, r) ... The original cost is at most (β̂ + ρ)µ̂_i ≤ (β̂ + ρ)(1 + δ)µ_i (19) ... Nearby rational parameters and sufficiently small fixed errors prove the (α⋆ + ε) assertion'; α(ρ,r) eq. (3), β(ρ,r) eq. (16), α⋆ = inf α(ρ,r) (Lemma 4.1).

import Mathlib

namespace ChoresWMMS

theorem rational_parameters_approx (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ r βh δ : ℚ, (1 : ℝ) < ρ ∧ (ρ : ℝ) < r ∧ 0 < (δ : ℝ) ∧
      (1 + Real.log ((r : ℝ) / ρ)) / ((1 + Real.log (ρ : ℝ)) / ρ - 1 / (r : ℝ)) < βh ∧
      ((βh : ℝ) + ρ) * (1 + δ) <
        sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) + ε := by sorry

end ChoresWMMS
