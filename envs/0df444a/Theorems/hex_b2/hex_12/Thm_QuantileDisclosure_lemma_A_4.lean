-- Prove2me | Theorems.hex_b2.hex_12.Thm_QuantileDisclosure_lemma_A_4
-- name    : QuantileDisclosure.lemma_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:06.16223+00:00
-- url     : https://prove2.me/theorems/b212d973-56cd-5887-ab91-414d01d3762f
-- title:
--   Lemma A.4 — convex posterior revenue
-- statement:
--   For every CMRS valuation and type distribution, posterior posted-price revenue is convex on all Borel probability measures on $[0,1]$.
--
--   Differences from the source:
--   - encoding: convexity on probability laws → the two-law Jensen inequality for every probability-law mixture; reason: direct expansion of convexity
--   - reading: Assumption 2 (CMRS): v increasing in quality with the printed ratio of type-derivatives equal to tau(omega1)/tau(omega2) → v non-decreasing in quality, differentiable in type on [0,1], and dv/dtheta(theta,omega1)*tau(omega2) = dv/dtheta(theta,omega2)*tau(omega1) for some tau not identically zero (IsCMRS); reason: the paper calls theta*omega and theta(1-omega)+omega CMRS (pp. 32, 36), which are constant in quality at a boundary type and have zero type-derivatives where the printed ratio is undefined; the cross-multiplied form is the separability the proof of Lemma A.3 uses
-- source:
--   arXiv:2602.01066v1, Lemma A.4, p. 34 (PDF 34)

import Definitions.hex_24.hex_7e.Def_QuantileDisclosure_Cmrs

open MeasureTheory
open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma A.4 (p. 34): convexity on all probability posteriors. -/
theorem lemma_A_4 (v : Valuation) (hv : IsCMRS v) (D : ProbabilityMeasure Quality) :
    ∀ (μ₁ μ₂ μ : ProbabilityMeasure Quality) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (μ : Measure Quality) =
        ENNReal.ofReal t • (μ₁ : Measure Quality) +
          ENNReal.ofReal (1 - t) • (μ₂ : Measure Quality) →
      posteriorPostedRevenue v D μ ≤
        ENNReal.ofReal t * posteriorPostedRevenue v D μ₁ +
          ENNReal.ofReal (1 - t) * posteriorPostedRevenue v D μ₂ := by sorry

end QuantileDisclosure
