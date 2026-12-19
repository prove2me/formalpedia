-- Prove2me | Theorems.hex_80.hex_61.Thm_ChoresWMMS_alpha_star_bracket
-- name    : ChoresWMMS.alpha_star_bracket
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:38:53.136588+00:00
-- url     : https://prove2.me/theorems/806167c9-0b5e-5745-8e54-3449a99b3a9e
-- title:
--   $4.1242\le\alpha^\star\le 4.12424$ for $\alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}$ (Lemma 4.1)
-- statement:
--   This brackets the optimal parameter value $\alpha^\star$ of the multiscale WMMS upper bound.
--
--   For $1<\rho<r$ let
--   $$
--   \alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r},
--   $$
--   the approximation guarantee of eq. (3), and let $\alpha^\star=\inf_{1<\rho<r}\alpha(\rho,r)$. Then:
--
--   1. $\alpha(\rho,r)\ge 4.1242$ for all $1<\rho<r$, i.e. $\alpha^\star\ge 4.1242$;
--   2. at the explicit rational parameters $\rho=1.1024$, $r=3.0218$,
--   $$
--   \alpha(1.1024,\,3.0218)\le 4.12424 ,
--   $$
--   so $\alpha^\star\le 4.12424$.
--
--   The source's Lemma 4.1 states $\alpha^\star=4.124234527\ldots$, and its Theorem 4.2 states that explicit rational parameters give a $4.12424$ guarantee. This result confirms the second claim and brackets the first to four decimals: $4.1242\le\alpha^\star\le4.12424$. Part 1 also shows that no choice of the two parameters can push the multiscale analysis below $4.1242$.
--
--   **Formalization Note** Both parts are stated directly in terms of the closed-form expression, without a separate definition of $\alpha$ or $\alpha^\star$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 4, eq. (3), Lemma 4.1 and Theorem 4.2 ('Explicit rational parameters give a polynomial-time 4.12424 guarantee'), p. 4; mission resource companion to arXiv:2510.06581v2.

import Mathlib

namespace ChoresWMMS

theorem alpha_star_bracket :
    (∀ ρ r : ℝ, 1 < ρ → ρ < r →
      (4.1242 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) ∧
    ((1 : ℝ) < 1.1024 ∧ (1.1024 : ℝ) < 3.0218 ∧
      (1.1024 : ℝ) + (1 + Real.log (3.0218 / 1.1024)) / ((1 + Real.log 1.1024) / 1.1024 - 1 / 3.0218)
        ≤ 4.12424) := by sorry

end ChoresWMMS
