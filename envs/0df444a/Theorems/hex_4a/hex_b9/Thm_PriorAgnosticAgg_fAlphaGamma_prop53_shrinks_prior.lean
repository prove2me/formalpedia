-- Prove2me | Theorems.hex_4a.hex_b9.Thm_PriorAgnosticAgg_fAlphaGamma_prop53_shrinks_prior
-- name    : PriorAgnosticAgg.fAlphaGamma_prop53_shrinks_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:43:13.727829+00:00
-- url     : https://prove2.me/theorems/4ab9a434-1a87-5888-858b-d099f823d3c8
-- title:
--   Proposition 5.3's aggregator shrinks the prior toward $\tfrac12$ on uninformative profiles
-- statement:
--   **The aggregator of Proposition 5.3 is not prior-consistent.** Proposition 5.3 (p. 23) uses the generalized log-odds aggregator $f^{\mu}_{\alpha,\gamma}$ with $\alpha=0.656089$ and $\gamma=0.498268$, for which
--   $$2\alpha-\gamma=0.81391<1 .$$
--   Hence, when both experts report the prior mean $\mu$ (uninformative signals, where the omniscient forecast is $\mu$), the aggregator returns a forecast strictly closer to $\tfrac12$: for every $\mu\in(\tfrac12,1)$,
--   $$f^{\mu}_{0.656089,\,0.498268}(\mu,\mu)<\mu .$$
--
--   So the minimax-optimal tuning deliberately gives up exactness on uninformative profiles, where it incurs positive regret, in exchange for robustness against the unknown state space. A prior-consistent choice would require $2\alpha-\gamma=1$, by the companion characterization.
--
--   **Formalization Note** The decimal parameters are exact rationals in Lean (`0.656089`, `0.498268`).
-- source:
--   arXiv:2604.24517v2, Definition 5.2 and Proposition 5.3 (pp. 22-23)

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg
theorem fAlphaGamma_prop53_shrinks_prior (μ : ℝ) (h0 : 1 / 2 < μ) (h1 : μ < 1) :
    fAlphaGamma 0.656089 0.498268 μ μ μ < μ := by sorry
end PriorAgnosticAgg
