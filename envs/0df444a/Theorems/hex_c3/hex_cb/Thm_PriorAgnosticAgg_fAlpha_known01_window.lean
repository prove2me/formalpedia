-- Prove2me | Theorems.hex_c3.hex_cb.Thm_PriorAgnosticAgg_fAlpha_known01_window
-- name    : PriorAgnosticAgg.fAlpha_known01_window
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:55:13.694216+00:00
-- url     : https://prove2.me/theorems/c3cbd082-d66f-59fd-b515-0edc4198c9c7
-- title:
--   Proposition 3.5's parameter is forced: $R_{\{0,1\}}(f_\alpha)\le0.0226\Rightarrow\alpha\in[0.505,0.53]$
-- statement:
--   **The parameter in Proposition 3.5 is essentially forced.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$. Let $R_{\{0,1\}}(f)$ be the worst-case expected squared regret over all priors and all conditionally independent information structures with the known state space $\Theta=\{0,1\}$. For every real $\alpha$,
--   $$R_{\{0,1\}}(f_\alpha)\le 0.0226\quad\Longrightarrow\quad \frac{101}{200}\le\alpha\le\frac{53}{100},\qquad\text{i.e. } \alpha\in[0.505,\,0.53].$$
--
--   Proposition 3.5 asserts that $\alpha=0.5168$ achieves regret $\approx0.022599<0.0226$. This theorem shows that only parameters within a window of width $0.025$ around it can reach the benchmark $0.0226$, the value reported for the numerical aggregator of Guo et al. (2025). Equivalently, every $\alpha\notin[0.505,0.53]$ has $R_{\{0,1\}}(f_\alpha)\ge0.0226005$.
--
--   **Formalization Note** `Reg f C` is the platform's worst-case regret over instances in class `C`, valued in `EReal`. The class here consists of conditionally independent instances with $\theta_1=0$ and $\theta_2=1$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 and Proposition 3.5 (α = 0.5168, regret ≈ 0.022599 < 0.0226); Table 4

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem fAlpha_known01_window (α : ℝ)
    (h : Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ (((226/10000 : ℝ)) : EReal)) :
    (101/200:ℝ) ≤ α ∧ α ≤ (53/100:ℝ) := by sorry
end PriorAgnosticAgg
