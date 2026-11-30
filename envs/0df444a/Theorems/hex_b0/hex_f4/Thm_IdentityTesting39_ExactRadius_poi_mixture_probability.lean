-- Prove2me | Theorems.hex_b0.hex_f4.Thm_IdentityTesting39_ExactRadius_poi_mixture_probability
-- name    : IdentityTesting39.ExactRadius.poi_mixture_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:38:24.294674+00:00
-- url     : https://prove2.me/theorems/b0f419a0-bbab-4e00-8702-b6c88e2eb769
-- title:
--   Poisson mixtures of probability priors are probability laws
-- statement:
--   Let $\iota$ be a finite label set, $n\in\mathbb R$, and let $\pi$ be a probability measure on $\mathbb R^\iota$. The Poisson mixture $\mathbb E_{p\sim\pi}\bigotimes_i\mathrm{Poi}(np_i)$ on $\mathbb N^\iota$, defined through its singleton masses $\int\prod_i\mathrm{Poi}(np_i)\{x_i\}\,d\pi(p)$, is a probability measure.
--
--   **Formalization Note** Negative rates are truncated to zero by `Real.toNNReal`, so no sign condition on $\pi$ is needed.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §5, printed p.7 / PDF p.8 (product Poisson mixtures)

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §5, printed p.7 / PDF p.8: the Poisson mixture of a probability prior is a probability law. -/
theorem poi_mixture_probability (ι : Type) [Fintype ι] (n : ℝ) (π : Measure (ι → ℝ))
    (hπ : IsProbabilityMeasure π) : IsProbabilityMeasure (poissonMixture n π) := by sorry

end IdentityTesting39.ExactRadius
