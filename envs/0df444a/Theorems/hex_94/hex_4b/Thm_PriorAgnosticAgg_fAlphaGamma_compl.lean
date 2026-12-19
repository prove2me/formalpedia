-- Prove2me | Theorems.hex_94.hex_4b.Thm_PriorAgnosticAgg_fAlphaGamma_compl
-- name    : PriorAgnosticAgg.fAlphaGamma_compl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:02.99247+00:00
-- url     : https://prove2.me/theorems/944bf3da-f143-5272-8a32-62fd6f2fdab4
-- title:
--   Self-duality of $f_{\alpha,\gamma}$: $f^{1-\mu}_{\alpha,\gamma}(1-x_1,1-x_2)=1-f^{\mu}_{\alpha,\gamma}(x_1,x_2)$
-- statement:
--   The generalized log-odds aggregator of Definition 5.2 is
--   $$f_{\alpha,\gamma}^{\mu}(x_1,x_2)=\frac{1}{1+\left(\frac{\mu}{1-\mu}\right)^{\gamma}\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}},$$
--   equivalently $\operatorname{logit}f=\alpha\operatorname{logit}x_1+\alpha\operatorname{logit}x_2-\gamma\operatorname{logit}\mu$. It treats the two outcomes symmetrically. Relabelling $\omega\mapsto1-\omega$ maps the prior mean to $1-\mu$, the reports to $1-x_i$, and the forecast to its complement. For all real $\alpha,\gamma,\mu$ and all $x_1,x_2\in[0,1]$,
--   $$f_{\alpha,\gamma}^{1-\mu}(1-x_1,1-x_2)=1-f_{\alpha,\gamma}^{\mu}(x_1,x_2).$$
--   In log-odds form this is the statement that every logit changes sign. The identity also holds at the boundary conventions of the definition (reports $0$ or $1$, and degenerate priors $\mu\le0$ or $\mu\ge1$).
--
--   This self-duality is what makes the worst-case regret program of Proposition 5.3 invariant under the outcome relabelling, so the numerical search may be restricted to half of its parameter space.
--
--   **Formalization Note** $f^{\mu}_{\alpha,\gamma}$ is the mission's definition `fAlphaGamma α γ μ x₁ x₂`, which outputs $0$ for $\mu\le0$ and $1$ for $\mu\ge1$.
-- source:
--   arXiv:2604.24517v2, Definition 5.2 (generalized log-odds aggregation function), p. 22

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg
theorem fAlphaGamma_compl (α γ μ : ℝ) {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Set.Icc (0:ℝ) 1)
    (h₂ : x₂ ∈ Set.Icc (0:ℝ) 1) :
    fAlphaGamma α γ (1 - μ) (1 - x₁) (1 - x₂) = 1 - fAlphaGamma α γ μ x₁ x₂ := by sorry
end PriorAgnosticAgg
