-- Prove2me | Theorems.hex_7e.hex_50.Thm_PriorAgnosticAgg_RegM_kong_family_ge
-- name    : PriorAgnosticAgg.RegM_kong_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:19:55.117036+00:00
-- url     : https://prove2.me/theorems/7e50eaa1-0c93-50de-b306-049c7a2c9335
-- title:
--   Known marginals: $\inf_{\hat\lambda\in[0,1]}R^{\mathrm M}_{\mathrm{CI}}(f^{\hat\lambda}_{\mathrm{ap}})\ge0.0385$
-- statement:
--   **Tuning Kong et al.'s aggregator with the true prior mean cannot beat $0.0385$.** In the known-marginal setting (Section 5) the aggregator knows each expert's marginal report distribution, and hence the prior mean $\mu$. For $\hat\lambda\in[0,1]$ let $f^{\hat\lambda}_{\mu}$ be Kong et al.'s rule, Eqn. (7), with prior estimate $\hat\mu=\mu$, and let $R^{\mathrm M}_{\mathrm{CI}}$ be the worst-case expected squared regret over all conditionally independent information structures with unknown state space. Then
--   $$\inf_{\hat\lambda\in[0,1]}R^{\mathrm M}_{\mathrm{CI}}\bigl(f^{\hat\lambda}_{\mu}\bigr)\ \ge\ \frac{385}{10000}=0.0385 .$$
--
--   Table 6 of the source reports that optimizing $\hat\lambda$ gives $\hat\lambda=0.8$ with worst-case regret $0.0389$. This theorem shows that no other $\hat\lambda\in[0,1]$ can do substantially better, so the whole Kong family stays above $0.0385$. That is far from the generalized log-odds aggregator of Proposition 5.3, at $0.022763$.
--
--   **Formalization Note** The marginal-aware aggregator is `fun P₁ _ => fun x₁ x₂ => …` with $\mu$ = `∫ x, x ∂P₁`, the mean of expert 1's report distribution, as in the platform's Table 6 statements.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator) and Table 6 (known-marginal setting, prior estimate = true μ), Section 5.1

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
universe u

namespace PriorAgnosticAgg
theorem RegM_kong_family_ge :
    (((385/10000 : ℝ)) : EReal) ≤
      ⨅ l ∈ Set.Icc (0:ℝ) 1, RegM.{u} (fun P₁ _ => fun x₁ x₂ =>
          (1 - ∫ x, x ∂P₁) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - ∫ x, x ∂P₁) ^ (2 * l - 1) * x₁ * x₂ + (∫ x, x ∂P₁) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) Instance.IsCI := by sorry
end PriorAgnosticAgg
