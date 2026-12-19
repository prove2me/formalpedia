-- Prove2me | Theorems.hex_9f.hex_21.Thm_PriorAgnosticAgg_RegGen_fAlpha_two_thirds_eq
-- name    : PriorAgnosticAgg.RegGen_fAlpha_two_thirds_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:09:38.372216+00:00
-- url     : https://prove2.me/theorems/9f212563-31ad-5da2-826b-38e1e35475e1
-- title:
--   Log-odds aggregation with $\alpha=2/3$: $R_{\mathrm{Gen}}(f_{2/3})=1/4$
-- statement:
--   **The log-odds aggregator with $\alpha=\tfrac23$ is minimax-optimal on general information structures.** Let $f_{2/3}$ be the log-odds aggregation function of Definition 3.1 with $\alpha=\tfrac23$:
--   $$\operatorname{logit} f_{2/3}(x_1,x_2)=\tfrac23\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr),\qquad\text{i.e.}\qquad \frac{1-f_{2/3}}{f_{2/3}}=\Bigl(\frac{1-x_1}{x_1}\cdot\frac{1-x_2}{x_2}\Bigr)^{2/3}.$$
--   Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast $\mathbb E[\theta\mid s_1,s_2]$. The supremum is over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors and all information structures, with no independence or ordering assumption (Section 4.2). Then
--   $$R_{\mathrm{Gen}}(f_{2/3})=\frac14 .$$
--
--   By Corollary 4.2, $\tfrac14$ is the minimax value over general structures. The value $\alpha=\tfrac23$ lies next to the paper's choice $\alpha=0.656089$ in Proposition 5.3. With the results for $\alpha\in[0,\tfrac12]$ and $\alpha=\tfrac34$, general-structure optimality of $f_\alpha$ is now proved for $\alpha\in[0,\tfrac12]\cup\{\tfrac23,\tfrac34\}$, while it fails for every $\alpha>1$.
--
--   **Formalization Note** `RegGen f` is the platform's worst-case regret over all instances, valued in `EReal`; `fAlpha (2/3)` uses the platform's boundary convention for reports $0$ and $1$ and real powers for the odds.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregation function f_alpha, here alpha = 2/3) and Corollary 4.2 (general information structures: inf_f Reg = 1/4), Lemma 2.1 (regret = E[(f - p12)^2])

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlpha_two_thirds_eq : RegGen.{u} (fAlpha (2/3)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
