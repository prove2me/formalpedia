-- Prove2me | Theorems.hex_b0.hex_65.Thm_PriorAgnosticAgg_RegM_fAlphaGamma_zero_ge
-- name    : PriorAgnosticAgg.RegM_fAlphaGamma_zero_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:05:46.551027+00:00
-- url     : https://prove2.me/theorems/b0657fcc-51f3-54a6-9d40-a0090697f67d
-- title:
--   Without the prior-mean term: $\inf_{\alpha}R^{\mathrm M}_{\mathrm{CI}}(f_{\alpha,0})\ge0.02551$
-- statement:
--   **The prior-mean term of Definition 5.2 is necessary.** Let $f^{\mu}_{\alpha,\gamma}$ be the generalized log-odds aggregation function of Definition 5.2,
--   $$\operatorname{logit} f^{\mu}_{\alpha,\gamma}(x_1,x_2)=\alpha\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr)-\gamma\operatorname{logit}\mu ,$$
--   where $\mu$ is the prior mean read off from the experts' marginal report distributions. Let $R^{\mathrm M}_{\mathrm{CI}}$ be the worst-case expected squared regret of a marginal-aware aggregator over all conditionally independent information structures with unknown state space (Section 5). If the prior-mean term is switched off ($\gamma=0$), then for every real $\alpha$
--   $$R^{\mathrm M}_{\mathrm{CI}}\bigl(f_{\alpha,0}\bigr)\ \ge\ \frac{2551}{100000}=0.02551 .$$
--
--   For $\mu\in(0,1)$, $f^{\mu}_{\alpha,0}$ is just the log-odds aggregator $f_\alpha$ of Definition 3.1, so knowing the marginals does not help unless they are actually used. Proposition 5.3 reports $R^{\mathrm M}_{\mathrm{CI}}(f_{0.656089,\,0.498268})\approx0.022763$. The $\gamma\operatorname{logit}\mu$ correction therefore lowers the worst-case regret by about $2.7\cdot10^{-3}$, roughly 11%, and no choice of $\alpha$ alone can replace it.
--
--   **Formalization Note** `RegM g C` is the platform's worst-case regret of a marginal-aware aggregator over the class `C`, valued in `EReal`; the aggregator receives expert 1's marginal `P₁` and uses its mean as $\mu$.
-- source:
--   arXiv:2604.24517v2, Definition 5.2 and Proposition 5.3 (known-marginal setting), compared with Definition 3.1 and Theorem 3.2

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
universe u

namespace PriorAgnosticAgg
theorem RegM_fAlphaGamma_zero_ge :
    (((2551/100000 : ℝ)) : EReal) ≤
      ⨅ α : ℝ, RegM.{u} (fun P₁ _ => fAlphaGamma α 0 (∫ x, x ∂P₁)) Instance.IsCI := by sorry
end PriorAgnosticAgg
