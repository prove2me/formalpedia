-- Prove2me | Theorems.hex_cb.hex_f6.Thm_PriorAgnosticAgg_RegGen_fAlpha_one_eq
-- name    : PriorAgnosticAgg.RegGen_fAlpha_one_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:46:55.564485+00:00
-- url     : https://prove2.me/theorems/cbf6d4b8-b50d-5f8b-acb1-558eda978d76
-- title:
--   $R_{\mathrm{Gen}}(f_1)=1/4$: naive Bayes is minimax on general structures
-- statement:
--   **Naive Bayes aggregation is minimax-optimal on general information structures.** Let $f_1$ be the log-odds aggregation function of Definition 3.1 with $\alpha=1$:
--   $$\operatorname{logit} f_1(x_1,x_2)=\operatorname{logit}x_1+\operatorname{logit}x_2,\qquad\text{i.e.}\qquad f_1(x_1,x_2)=\frac{x_1x_2}{x_1x_2+(1-x_1)(1-x_2)}$$
--   for interior reports, with the boundary convention of the definition. This is the naive-Bayes rule for conditionally independent experts with prior $\tfrac12$. Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast $\mathbb E[\theta\mid s_1,s_2]$. The supremum is over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors and all information structures, with no independence or ordering assumption (Section 4.2). Then
--   $$R_{\mathrm{Gen}}(f_1)=\frac14 .$$
--
--   By Corollary 4.2, $\tfrac14$ is the minimax value over general structures, so $f_1$ is minimax-optimal there. Since $R_{\mathrm{Gen}}(f_\alpha)>\tfrac14$ for every $\alpha>1$ ([RegGen_fAlpha_gt_quarter](p2m:theorem/3573c8b9-bb87-515f-aa1c-e40397b67488)), $\alpha=1$ is the largest exponent for which the log-odds aggregator is optimal on general structures.
--
--   **Formalization Note** `RegGen f` is the platform's worst-case regret over all instances, valued in `EReal`. `fAlpha 1` uses the real power `((1-x)/x)^(1:ℝ)` and the platform's boundary convention for reports $0$ and $1$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregation function f_alpha, alpha = 1: naive Bayes), Corollary 4.2 (general information structures: inf_f Reg = 1/4), Lemma 2.1 (regret = E[(f - p12)^2])

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlpha_one_eq : RegGen.{u} (fAlpha 1) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
