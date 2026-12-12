-- Prove2me | Theorems.hex_c5.hex_a0.Thm_ExPostPrivacy_continuous_log_max
-- name    : ExPostPrivacy.continuous_log_max
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:37:12.027187+00:00
-- url     : https://prove2.me/theorems/c5a05438-e234-5abb-9d05-d6258d4edaa8
-- title:
--   Exact maximum law of a continuous exponential martingale
-- statement:
--   Suppose a continuous real process L starts at zero almost surely, its exponential is a martingale, and that exponential converges almost surely to zero at infinity. Then the probability that L ever reaches any positive level c is exp(−c). The time set is all nonnegative real times.
-- source:
--   General supporting result for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix A, Lemmas A.2 and A.3. The Gaussian mixing distribution may also be a point mass.

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ExPostPrivacy

theorem continuous_log_max {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : ℝ≥0 → Ω → ℝ)
    (h0 : ∀ᵐ w ∂μ, L 0 w = 0)
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => L t w))
    (ht : ∀ᵐ w ∂μ, Tendsto (fun t => Real.exp (L t w)) atTop (𝓝 0))
    (hm : ∃ F : Filtration ℝ≥0 m, Martingale (fun t w => Real.exp (L t w)) F μ)
    (c : ℝ) (hp : 0 < c) :
    μ {w | ∃ t, c ≤ L t w} = ENNReal.ofReal (Real.exp (-c)) := by sorry

end ExPostPrivacy
