-- Prove2me | Theorems.hex_c2.hex_ff.Thm_PriorAgnosticAgg_Reg_known01_fAlpha_overextremizing_ge
-- name    : PriorAgnosticAgg.Reg_known01_fAlpha_overextremizing_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:34:11.060228+00:00
-- url     : https://prove2.me/theorems/c2ff982e-1b33-5d9a-aa48-e18eb1ab7a16
-- title:
--   Naive Bayes or beyond, known states: $\inf_{\alpha\ge1}R_{\{0,1\}}(f_\alpha)\ge0.03817$
-- statement:
--   **Naive Bayes and more aggressive extremization cost at least $0.0381$ when the states are known to be $\{0,1\}$.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$. Let $R_{\{0,1\}}(f)$ be the worst-case expected squared regret over all priors $\lambda$ and all conditionally independent information structures with state space $\Theta=\{0,1\}$ (the known-state setting of Proposition 3.5). Then
--   $$\inf_{\alpha\ge1}R_{\{0,1\}}(f_\alpha)\ \ge\ \frac{3817}{100000}=0.03817 .$$
--
--   For $\alpha=1$, $f_1$ is the naive-Bayes rule that adds the experts' log-odds. With binary states, this is exactly the Bayesian posterior when the prior is $\tfrac12$. Proposition 3.5's $f_{0.5168}$ has $R_{\{0,1\}}\approx0.022599$ (by the paper's numerics), so every $\alpha\ge1$ is worse by roughly $69\%$. Together with the bound $\inf_{\alpha\le1/2}R_{\{0,1\}}(f_\alpha)\ge0.02289$ for non-extremizing parameters, the good parameters lie in $(\tfrac12,1)$ in the known-state setting as well.
--
--   **Formalization Note** `Reg f C` is the platform's worst-case regret over instances in class `C`, valued in `EReal`. The class here consists of conditionally independent instances with $\theta_1=0$ and $\theta_2=1$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Proposition 3.5 (known states {0,1}), Section 3 (α = 1 is naive Bayes / summing log-odds)

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg_known01_fAlpha_overextremizing_ge :
    (((3817/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Ici (1:ℝ), Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
