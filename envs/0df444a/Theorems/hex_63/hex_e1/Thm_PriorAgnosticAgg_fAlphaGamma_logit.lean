-- Prove2me | Theorems.hex_63.hex_e1.Thm_PriorAgnosticAgg_fAlphaGamma_logit
-- name    : PriorAgnosticAgg.fAlphaGamma_logit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:08:19.17769+00:00
-- url     : https://prove2.me/theorems/63e1e7b3-ad7b-5df9-91fd-43a600f54555
-- title:
--   Log-odds form of $f_{\alpha,\gamma}$
-- statement:
--   For a prior mean $\mu\in(0,1)$, reports $x_1,x_2\in(0,1)$ and any $\alpha,\gamma\in\mathbb R$, the generalized log-odds aggregator of Definition 5.2 satisfies
--   $$\operatorname{logit} f_{\alpha,\gamma}(x_1,x_2)=\alpha\operatorname{logit}x_1+\alpha\operatorname{logit}x_2-\gamma\operatorname{logit}\mu,\qquad \operatorname{logit}x=\log\frac{x}{1-x}.$$
--
--   The term $-\gamma\operatorname{logit}\mu$ partially removes the prior, which is double-counted when the two experts' log-odds are added. This is the equivalent form stated in Definition 5.2.
-- source:
--   arXiv:2604.24517v2, Definition 5.2, p. 23

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg
theorem fAlphaGamma_logit (α γ μ x₁ x₂ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (h10 : 0 < x₁) (h11 : x₁ < 1)
    (h20 : 0 < x₂) (h21 : x₂ < 1) :
    Real.log (fAlphaGamma α γ μ x₁ x₂ / (1 - fAlphaGamma α γ μ x₁ x₂)) =
      α * Real.log (x₁ / (1 - x₁)) + α * Real.log (x₂ / (1 - x₂)) - γ * Real.log (μ / (1 - μ)) := by sorry
end PriorAgnosticAgg
