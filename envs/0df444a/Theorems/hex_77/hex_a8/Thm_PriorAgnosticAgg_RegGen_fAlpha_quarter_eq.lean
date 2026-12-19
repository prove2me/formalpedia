-- Prove2me | Theorems.hex_77.hex_a8.Thm_PriorAgnosticAgg_RegGen_fAlpha_quarter_eq
-- name    : PriorAgnosticAgg.RegGen_fAlpha_quarter_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:09:22.403215+00:00
-- url     : https://prove2.me/theorems/77a8b043-60bc-5ea2-8e40-7e7178735f91
-- title:
--   Log-odds aggregation with $\alpha=1/4$: $R_{\mathrm{Gen}}(f_{1/4})=1/4$
-- statement:
--   **The log-odds aggregator with $\alpha=\tfrac14$ is minimax-optimal on general information structures.** Let $f_{1/4}$ be the log-odds aggregation function of Definition 3.1 with $\alpha=\tfrac14$:
--   $$\operatorname{logit} f_{1/4}(x_1,x_2)=\tfrac14\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr),\qquad\text{i.e.}\qquad \frac{1-f_{1/4}}{f_{1/4}}=\Bigl(\frac{1-x_1}{x_1}\cdot\frac{1-x_2}{x_2}\Bigr)^{1/4}.$$
--   Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast $\mathbb E[\theta\mid s_1,s_2]$. The supremum is over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors and all information structures, with no independence or ordering assumption (Section 4.2). Then
--   $$R_{\mathrm{Gen}}(f_{1/4})=\frac14 .$$
--
--   By Corollary 4.2, $\tfrac14$ is the minimax value over general structures. Together with the cases $\alpha=\tfrac12$ and $\alpha=\tfrac34$, this shows that strongly shrinking log-odds aggregators are also minimax-optimal on general structures. Numerically the same holds for every $\alpha\le1$.
--
--   **Formalization Note** `RegGen f` is the platform's worst-case regret over all instances, valued in `EReal`; `fAlpha (1/4)` uses the platform's boundary convention for reports $0$ and $1$ and real powers for the odds.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregation function f_alpha, here alpha = 1/4) and Corollary 4.2 (general information structures: inf_f Reg = 1/4), Lemma 2.1 (regret = E[(f - p12)^2])

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlpha_quarter_eq : RegGen.{u} (fAlpha (1/4)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
