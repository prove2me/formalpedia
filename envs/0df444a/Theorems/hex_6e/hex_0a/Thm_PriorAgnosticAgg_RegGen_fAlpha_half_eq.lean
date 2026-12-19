-- Prove2me | Theorems.hex_6e.hex_0a.Thm_PriorAgnosticAgg_RegGen_fAlpha_half_eq
-- name    : PriorAgnosticAgg.RegGen_fAlpha_half_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:55:02.247299+00:00
-- url     : https://prove2.me/theorems/6e0a87e9-55a8-53af-b395-24735dc94422
-- title:
--   Geometric pooling of odds: $R_{\mathrm{Gen}}(f_{1/2})=1/4$
-- statement:
--   **Geometric pooling of odds is minimax-optimal on general information structures.** Let $f_{1/2}$ be the log-odds aggregation function of Definition 3.1 with $\alpha=\tfrac12$:
--   $$\operatorname{logit} f_{1/2}(x_1,x_2)=\tfrac12\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr),\qquad\text{i.e.}\qquad \frac{1-f_{1/2}}{f_{1/2}}=\sqrt{\frac{1-x_1}{x_1}\cdot\frac{1-x_2}{x_2}} .$$
--   Its output odds are the geometric mean of the two experts' odds. Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast $\mathbb E[\theta\mid s_1,s_2]$. The supremum is over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors and all information structures, with no independence or ordering assumption (Section 4.2). Then
--   $$R_{\mathrm{Gen}}(f_{1/2})=\frac14 .$$
--
--   By Corollary 4.2, $\tfrac14$ is the minimax value over general structures, there attained by the constant forecast $\tfrac12$. Hence $f_{1/2}$, which does use the reports, loses nothing against this most pessimistic benchmark. Not every report-respecting aggregator does: numerically, $\min(x_1,x_2)$ and $\max(x_1,x_2)$ have general worst-case regret about $0.301$, and $f_\alpha$ with $\alpha=1.5$ about $0.285$.
--
--   **Formalization Note** `RegGen f` is the platform's worst-case regret over all instances, valued in `EReal`; `fAlpha (1/2)` uses the platform's boundary convention for reports $0$ and $1$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregation function f_alpha, here alpha = 1/2) and Corollary 4.2 (general information structures: inf_f Reg = 1/4), Lemma 2.1 (regret = E[(f - p12)^2])

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlpha_half_eq : RegGen.{u} (fAlpha (1/2)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
