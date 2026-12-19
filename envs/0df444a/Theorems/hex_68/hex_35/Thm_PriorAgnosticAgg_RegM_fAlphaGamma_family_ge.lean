-- Prove2me | Theorems.hex_68.hex_35.Thm_PriorAgnosticAgg_RegM_fAlphaGamma_family_ge
-- name    : PriorAgnosticAgg.RegM_fAlphaGamma_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:22:10.619337+00:00
-- url     : https://prove2.me/theorems/68350f6a-f99b-5708-ad80-35c91cfa9645
-- title:
--   $\inf_{\alpha,\gamma}R^{\mathrm{M}}_{\mathrm{CI}}(f_{\alpha,\gamma})\ge0.02276$
-- statement:
--   **Proposition 5.3's aggregator is essentially optimal among generalized log-odds aggregators.** Let $f^{\mu}_{\alpha,\gamma}$ be the generalized log-odds aggregation function of Definition 5.2, which uses the prior mean $\mu$ inferred from the experts' marginal report distributions. Let $R^{\mathrm{M}}_{\mathrm{CI}}(g)$ be the worst-case expected squared regret of a marginal-aware aggregator $g$ over all conditionally independent information structures with unknown state space, as in Section 5. Then
--   $$\inf_{\alpha\in[0,1]}\ \inf_{\gamma\in\mathbb R}\ R^{\mathrm{M}}_{\mathrm{CI}}\bigl(f^{\mu}_{\alpha,\gamma}\bigr)\ \ge\ \frac{2276}{100000}=0.02276 .$$
--
--   Proposition 5.3 shows that $(\alpha,\gamma)=(0.656089,0.498268)$ achieves worst-case regret $\approx0.022763<0.0228$. So within the whole two-parameter family (Definition 5.2 allows $\alpha\in[0,1]$, $\gamma\in[-1,1]$; the bound holds for every real $\gamma$), the optimal worst-case regret lies in $[0.02276,\,0.022763]$ up to the paper's numerics.
--
--   The family also stays above the universal lower bound $\tfrac{5\sqrt5-11}{8}\approx0.022542$ of Theorem 5.1, by at least $2\cdot10^{-4}$.
--
--   **Formalization Note** The marginal-aware aggregator is `fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)`, i.e. $\mu$ is the mean of expert 1's report distribution, exactly as in `proposition_5_3`. `RegM` is valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Definition 5.2, Proposition 5.3 and the worst-case configuration reported in its proof (Section 5.1)

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
universe u

namespace PriorAgnosticAgg
theorem RegM_fAlphaGamma_family_ge :
    (((2276/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Icc (0:ℝ) 1, ⨅ γ : ℝ,
        RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI := by sorry
end PriorAgnosticAgg
