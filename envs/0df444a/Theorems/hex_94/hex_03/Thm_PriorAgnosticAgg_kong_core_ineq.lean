-- Prove2me | Theorems.hex_94.hex_03.Thm_PriorAgnosticAgg_kong_core_ineq
-- name    : PriorAgnosticAgg.kong_core_ineq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:17:24.692684+00:00
-- url     : https://prove2.me/theorems/9403558b-8bf1-57d6-9aa9-7ff0998da916
-- title:
--   Interpolated dual certificate for Kong's $f^{\hat\lambda}_{\mathrm{ap}}$, $\tfrac12\le\hat\lambda\le1$
-- statement:
--   **Interpolated dual certificate for Kong et al.'s aggregator.** For $P,S>0$ let
--   $$x_1=\frac{P^2}{1+P^2},\qquad x_2=\frac{S^2}{1+S^2},\qquad \hat\mu=\frac{x_1+x_2}{2},$$
--   so that $P^2,S^2$ are the odds of the reports. For an exponent $b\in[0,1]$ put
--   $$K_b(x_1,x_2)=\frac{(1-\hat\mu)^{b}x_1x_2}{(1-\hat\mu)^{b}x_1x_2+\hat\mu^{b}(1-x_1)(1-x_2)}.$$
--   This is the aggregator $f^{\hat\lambda}_{\mathrm{ap}}$ of Eqn. (7) with $b=2\hat\lambda-1$. With
--   $$G_h(u)=\frac{u(u-1)}{u^2+6u+1},\qquad G_f(u)=\frac{u-1}{24}+\frac{25\,u(u-1)}{24\left(3\left(u-\frac16\right)^2+\frac{35}{12}\right)},$$
--   we have, for all $b\in[0,1]$ and $P,S>0$,
--   $$K_b(x_1,x_2)^2\le b\Bigl(\tfrac14+G_h(P^2)+G_h(S^2)\Bigr)+(1-b)\Bigl(\tfrac14+G_f(P^2)+G_f(S^2)\Bigr).$$
--
--   **Role.** This is the case $q=0$ of a pointwise dual inequality $(K_b(x_1,x_2)-q)^2\le\tfrac14+\psi(x_1,q)+\psi(x_2,q)$; the case $q=1$ follows from the symmetry $(P,S)\mapsto(1/P,1/S)$. $G_h$ is the $q=0$ value of the bounded multiplier certifying the Average-Prior rule $b=1$ ($\hat\lambda=1$). $G_f$ is that of the mixed multiplier certifying naive Bayes $b=0$ ($\hat\lambda=\tfrac12$). The inequality says that their convex combination certifies every intermediate $\hat\lambda$. It yields $R_{\mathrm{Gen}}(f^{\hat\lambda}_{\mathrm{ap}})=\tfrac14$ for $\hat\lambda\in[\tfrac12,1]$.
--
--   **Formalization Note** $\hat\mu^b$ is the real power `Real.rpow`; $G_h$ and $G_f$ are written out inline.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator, prior proxy (x1+x2)/2), Section 4.2 / Corollary 4.2 (general structures); auxiliary dual-certificate inequality for R_Gen = 1/4 (not stated in the paper)

import Mathlib

namespace PriorAgnosticAgg
theorem kong_core_ineq (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    ((1 - (P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (P ^ 2 / (1 + P ^ 2)) * (S ^ 2 / (1 + S ^ 2)) /
      ((1 - (P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (P ^ 2 / (1 + P ^ 2)) * (S ^ 2 / (1 + S ^ 2))
        + ((P ^ 2 / (1 + P ^ 2) + S ^ 2 / (1 + S ^ 2)) / 2) ^ b * (1 - P ^ 2 / (1 + P ^ 2))
          * (1 - S ^ 2 / (1 + S ^ 2)))) ^ 2
      ≤ b * (1 / 4 + P ^ 2 * (P ^ 2 - 1) / ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1)
          + S ^ 2 * (S ^ 2 - 1) / ((S ^ 2) ^ 2 + 6 * S ^ 2 + 1))
        + (1 - b) * (1 / 4
          + ((P ^ 2 - 1) / 24 + 25 * P ^ 2 * (P ^ 2 - 1) / (24 * (3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12)))
          + ((S ^ 2 - 1) / 24 + 25 * S ^ 2 * (S ^ 2 - 1) / (24 * (3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12)))) := by sorry
end PriorAgnosticAgg
