-- Prove2me | Theorems.hex_80.hex_2c.Thm_PriorAgnosticAgg_interp_core_ineq
-- name    : PriorAgnosticAgg.interp_core_ineq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:30:06.719647+00:00
-- url     : https://prove2.me/theorems/802c55cc-f26c-54c5-87d0-79b9a1946507
-- title:
--   Interpolated dual certificate for $f_\alpha$, $\tfrac12\le\alpha\le1$
-- statement:
--   **An interpolated dual-certificate inequality.** For $u>0$ put
--   $$G_{h}(u)=\frac{u(u-1)}{u^2+6u+1},\qquad G_{f}(u)=\frac{u-1}{24}+\frac{25\,u(u-1)}{24\left(3\left(u-\frac16\right)^2+\frac{35}{12}\right)} .$$
--   For every $\alpha\in[\tfrac12,1]$ and all $P,S>0$,
--   $$\left(\frac{(PS)^{2\alpha}}{1+(PS)^{2\alpha}}\right)^{2}\le(2-2\alpha)\Bigl(\tfrac14+G_h(P^2)+G_h(S^2)\Bigr)+(2\alpha-1)\Bigl(\tfrac14+G_f(P^2)+G_f(S^2)\Bigr).$$
--
--   **Role.** Write the reports in odds form, $u_i=\frac{x_i}{1-x_i}=P^2,S^2$. The left side is then $f_\alpha(x_1,x_2)^2$ for the log-odds aggregator of Definition 3.1, and this is the case $q=0$ of the pointwise dual inequality
--   $$(f_\alpha(x_1,x_2)-q)^2\le\tfrac14+\psi(x_1,q)+\psi(x_2,q).$$
--   The case $q=1$ follows by the symmetry $(P,S)\mapsto(1/P,1/S)$. Here $G_h$ is the $q=0$ value of the bounded multiplier $g_h(x)(q-x)$ with $g_h(x)=\frac{1-2x}{1+4x-4x^2}$, which certifies $\alpha=\frac12$. $G_f$ is the $q=0$ value of the mixed (partly unbounded) multiplier certifying $\alpha=1$. The inequality says that the convex combination with weights $2-2\alpha$ and $2\alpha-1$ certifies every intermediate $\alpha$. Together with the integration argument, it yields $R_{\mathrm{Gen}}(f_\alpha)=\frac14$ for all $\alpha\in[\frac12,1]$, the minimax value of Corollary 4.2.
--
--   **Formalization Note** $(PS)^{2\alpha}$ is the real power `Real.rpow`; $G_h$ and $G_f$ are written out inline.
-- source:
--   arXiv:2604.24517v2, Section 4.2 / Corollary 4.2 (general information structures) and Definition 3.1 (log-odds aggregator f_alpha); auxiliary dual-certificate inequality for the upper bound R_Gen(f_alpha) <= 1/4, 1/2 <= alpha <= 1 (not stated in the paper)

import Mathlib

namespace PriorAgnosticAgg
theorem interp_core_ineq (α : ℝ) (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) (P S : ℝ) (hP : 0 < P) (hS : 0 < S) :
    ((P * S) ^ (2 * α) / (1 + (P * S) ^ (2 * α))) ^ 2 ≤
      (2 - 2 * α) * (1 / 4 + P ^ 2 * (P ^ 2 - 1) / ((P ^ 2) ^ 2 + 6 * P ^ 2 + 1)
          + S ^ 2 * (S ^ 2 - 1) / ((S ^ 2) ^ 2 + 6 * S ^ 2 + 1))
        + (2 * α - 1) * (1 / 4
          + ((P ^ 2 - 1) / 24 + 25 * P ^ 2 * (P ^ 2 - 1) / (24 * (3 * (P ^ 2 - 1 / 6) ^ 2 + 35 / 12)))
          + ((S ^ 2 - 1) / 24 + 25 * S ^ 2 * (S ^ 2 - 1) / (24 * (3 * (S ^ 2 - 1 / 6) ^ 2 + 35 / 12)))) := by sorry
end PriorAgnosticAgg
