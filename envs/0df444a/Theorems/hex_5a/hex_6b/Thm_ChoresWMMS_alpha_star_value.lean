-- Prove2me | Theorems.hex_5a.hex_6b.Thm_ChoresWMMS_alpha_star_value
-- name    : ChoresWMMS.alpha_star_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:22:25.662256+00:00
-- url     : https://prove2.me/theorems/5a6b0379-186c-5406-b1e2-e59d07d67080
-- title:
--   $4.124234527<\alpha^\star<4.124234528$ (Lemma 4.1)
-- statement:
--   The optimal constant $\alpha^\star$ of the universal upper bound, to nine decimal places.
--
--   For $1<\rho<r$ let
--   $$
--   \alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}
--   $$
--   (eq. (3)), and let $\alpha^\star=\inf_{1<\rho<r}\alpha(\rho,r)$. Then
--   $$
--   4.124234527\;<\;\alpha^\star\;<\;4.124234528 .
--   $$
--
--   This is the numerical content of Lemma 4.1 ($\alpha^\star=4.124234527128370976\ldots$). Combined with the existence of $\alpha^\star$-WMMS allocations (Theorem 4.2), it gives the paper's headline upper bound: every chore instance with positive weights admits an $\alpha^\star$-WMMS allocation with $\alpha^\star<4.124234528$, narrowing the gap for the optimal universal factor to $[e,\,4.124234528]$.
--
--   **Formalization Note** The infimum is written as `sInf` of the image of $\{(\rho,r):1<\rho<r\}$ under $\alpha$, the same expression as in `ChoresWMMS.exists_alpha_star_wmms`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Lemma 4.1, p. 4: 'α⋆ = 4.124234527128370976...', with eq. (3) defining α(ρ, r); proof in Appendix (Section 7, p. 17, eqs. (31)-(32), α∗ ≈ 4.124234527128371); abstract and Section 6: 'every instance admits an α⋆-WMMS allocation with α⋆ < 4.124234528'

import Mathlib

namespace ChoresWMMS

theorem alpha_star_value :
    (4.124234527 : ℝ) <
      sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) ∧
    sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) < 4.124234528 := by sorry

end ChoresWMMS
