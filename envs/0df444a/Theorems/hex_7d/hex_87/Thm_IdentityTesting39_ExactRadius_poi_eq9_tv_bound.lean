-- Prove2me | Theorems.hex_7d.hex_87.Thm_IdentityTesting39_ExactRadius_poi_eq9_tv_bound
-- name    : IdentityTesting39.ExactRadius.poi_eq9_tv_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:38:35.132203+00:00
-- url     : https://prove2.me/theorems/7d876624-2f36-4c07-8a9b-932487b97ba8
-- title:
--   Poisson mixture versus Poisson at the mean: $\operatorname{TV}\le n^2\operatorname{Var}U$
-- statement:
--   Let $U\ge 0$ be a random variable with law $\mu$ and finite second moment, with mean $r=\mathbb E U$ and variance $v=\operatorname{Var}U$, and let $n\ge 0$. Write $\mathbb E\,\mathrm{Poi}(nU)$ for the Poisson mixture on $\mathbb N$ whose mass at $m$ is $\mathbb E\,[e^{-nU}(nU)^m/m!]$. Then this mixture is a probability law and
--
--   $$\operatorname{TV}\bigl(\mathbb E\,\mathrm{Poi}(nU),\ \mathrm{Poi}(nr)\bigr)\le n^2 v.$$
--
--   This is the basic observation-closeness estimate for independent scalar Poisson intensities used in the lower-bound constructions of §§6 and 9.
--
--   **Formalization Note** Total variation is $\sup_A|P(A)-Q(A)|$ over measurable $A\subseteq\mathbb N$ (`MarkovChainCLT.tvDist`); rates enter Mathlib's Poisson law through `Real.toNNReal`.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §5, display (9), printed p.6 / PDF p.7

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §5, display (9), printed p.6 / PDF p.7. -/
theorem poi_eq9_tv_bound (μ : Measure ℝ) (n : ℝ) (hμ : NonnegativeSecondMomentLaw μ) (hn : 0 ≤ n) :
    IsProbabilityMeasure (scalarPoissonMixture n μ) ∧
      MarkovChainCLT.tvDist (scalarPoissonMixture n μ)
        (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤ n^2*scalarVariance μ := by sorry

end IdentityTesting39.ExactRadius
