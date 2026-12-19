-- Prove2me | Theorems.hex_4a.hex_57.Thm_PriorAgnosticAgg_kong_eq_fAlphaGamma
-- name    : PriorAgnosticAgg.kong_eq_fAlphaGamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:28.405965+00:00
-- url     : https://prove2.me/theorems/4a571a2c-2a14-5cf6-b998-d3732cdedd63
-- title:
--   Kong et al.'s aggregator with true prior is $f_{1,\,2\hat\lambda-1}$
-- statement:
--   Section 5 compares the generalized log-odds aggregator of Definition 5.2,
--   $$\operatorname{logit} f_{\alpha,\gamma}(x_1,x_2)=\alpha\operatorname{logit}x_1+\alpha\operatorname{logit}x_2-\gamma\operatorname{logit}\mu ,$$
--   with the parameterized aggregator of Kong et al. (2024), Eqn. (7), evaluated at the true prior mean $\hat\mu=\mu$ (Table 6):
--   $$f^{\hat\lambda}_{ap}(x_1,x_2)=\frac{(1-\mu)^{2\hat\lambda-1}x_1x_2}{(1-\mu)^{2\hat\lambda-1}x_1x_2+\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)} .$$
--   This theorem shows that Kong's family is the one-parameter slice $\alpha=1$ of the family $f_{\alpha,\gamma}$. For every $\hat\lambda\in\mathbb R$, every prior mean $\mu\in(0,1)$ and all reports $x_1,x_2\in(0,1)$,
--   $$f^{\hat\lambda}_{ap}(x_1,x_2)=f_{1,\,2\hat\lambda-1}(x_1,x_2).$$
--   For example, the baseline of Table 6 with $\hat\lambda=0.8$ is $f_{1,0.6}$.
--
--   The identity places the known-marginal baselines of Table 6 inside the two-parameter family optimized in Proposition 5.3. The improvement of $f_{0.656089,\,0.498268}$ therefore comes from tempering the experts' log-odds ($\alpha<1$), not only from the prior correction $\gamma$.
--
--   **Formalization Note** $f_{\alpha,\gamma}$ is the mission's definition `fAlphaGamma α γ μ x₁ x₂`. Real powers are `Real.rpow`, so $2\hat\lambda-1$ may be any real number.
-- source:
--   arXiv:2604.24517v2, Definition 5.2 and Table 6 (Kong et al. (2024) with true μ), p. 23; Eqn. (7), p. 13

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg
theorem kong_eq_fAlphaGamma (lamh μ x₁ x₂ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1)
    (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1) (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    (1 - μ) ^ (2 * lamh - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * lamh - 1) * x₁ * x₂ + μ ^ (2 * lamh - 1) * (1 - x₁) * (1 - x₂))
      = fAlphaGamma 1 (2 * lamh - 1) μ x₁ x₂ := by sorry
end PriorAgnosticAgg
