-- Prove2me | Theorems.hex_ca.hex_57.Thm_PriorAgnosticAgg_fAlphaGamma_reduces
-- name    : PriorAgnosticAgg.fAlphaGamma_reduces
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:37:59.789953+00:00
-- url     : https://prove2.me/theorems/ca57cd97-ba57-58ce-9de9-e3aca19b93fd
-- title:
--   $f_{\alpha,0}=f_\alpha$ and $f_{\alpha,\gamma}=f_\alpha$ at $\mu=1/2$
-- statement:
--   The generalized log-odds aggregator of Definition 5.2,
--   $$f_{\alpha,\gamma}(x_1,x_2)=\frac{1}{1+\big(\frac{\mu}{1-\mu}\big)^{\gamma}\big(\frac{1-x_1}{x_1}\big)^{\alpha}\big(\frac{1-x_2}{x_2}\big)^{\alpha}},\qquad \operatorname{logit} f_{\alpha,\gamma}=\alpha\operatorname{logit}x_1+\alpha\operatorname{logit}x_2-\gamma\operatorname{logit}\mu,$$
--   extends the log-odds aggregator $f_\alpha$ of Definition 3.1. For every $\alpha$, $\gamma$ and every prior mean $\mu\in(0,1)$:
--   1. with $\gamma=0$ the prior correction disappears, and $f_{\alpha,0}=f_\alpha$;
--   2. with $\mu=\tfrac12$ the prior log-odds vanish, and $f_{\alpha,\gamma}=f_\alpha$ for every $\gamma$.
--
--   Both identities hold as functions on all report pairs, including the boundary conventions of the two definitions. In particular, the Proposition 5.3 aggregator departs from $f_\alpha$ only through the term $-\gamma\operatorname{logit}\mu$, which uses the prior mean inferred from the marginals.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8) and Definition 5.2 (p. 23)

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg
theorem fAlphaGamma_reduces (α γ μ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1) :
    fAlphaGamma α 0 μ = fAlpha α ∧ fAlphaGamma α γ (1 / 2) = fAlpha α := by sorry
end PriorAgnosticAgg
