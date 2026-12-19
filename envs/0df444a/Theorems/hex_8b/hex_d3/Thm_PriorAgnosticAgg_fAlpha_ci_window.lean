-- Prove2me | Theorems.hex_8b.hex_d3.Thm_PriorAgnosticAgg_fAlpha_ci_window
-- name    : PriorAgnosticAgg.fAlpha_ci_window
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:49:07.557111+00:00
-- url     : https://prove2.me/theorems/8bd3cf23-fc8f-5351-b685-7319f4c93603
-- title:
--   Theorem 3.2's parameter is forced: $R_{\mathrm{CI}}(f_\alpha)\le0.025512\Rightarrow\alpha\in[0.58,0.5875]$
-- statement:
--   **The parameter in Theorem 3.2 is essentially forced.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$, and let $R_{\mathrm{CI}}(f)$ be the worst-case expected squared regret over all priors, all state spaces $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$ and all conditionally independent information structures (Section 2). For every real $\alpha$,
--   $$R_{\mathrm{CI}}(f_\alpha)\le 0.025512\quad\Longrightarrow\quad \frac{29}{50}\le\alpha\le\frac{47}{80},\qquad\text{i.e. } \alpha\in[0.58,\,0.5875].$$
--
--   Theorem 3.2 asserts that $\alpha=0.585$ achieves worst-case regret at most $0.025512$. This theorem shows that no parameter outside a window of width $0.0075$ around it can match that guarantee. Equivalently, every $\alpha\notin[0.58,0.5875]$ has $R_{\mathrm{CI}}(f_\alpha)\ge0.0255121$.
--
--   **Formalization Note** `RegCI f` is the platform's worst-case regret over conditionally independent instances, valued in `EReal`. The hypothesis is the inequality $R_{\mathrm{CI}}(f_\alpha)\le0.025512$ in `EReal`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 and Theorem 3.2 (α = 0.585, regret ≤ 0.025512); Figure 1 (regret as a function of α)

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem fAlpha_ci_window (α : ℝ) (h : RegCI.{u} (fAlpha α) ≤ (((25512/1000000 : ℝ)) : EReal)) :
    (29/50:ℝ) ≤ α ∧ α ≤ (47/80:ℝ) := by sorry
end PriorAgnosticAgg
