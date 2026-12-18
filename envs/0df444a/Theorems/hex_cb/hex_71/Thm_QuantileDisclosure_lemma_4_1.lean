-- Prove2me | Theorems.hex_cb.hex_71.Thm_QuantileDisclosure_lemma_4_1
-- name    : QuantileDisclosure.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:48.471851+00:00
-- url     : https://prove2.me/theorems/cb7187c2-a0ed-5503-a5a2-1b9928723548
-- title:
--   Lemma 4.1 — shape of the posted-price revenue function
-- statement:
--   For every linear valuation and type distribution, $h_{v,D}$ is nonnegative, nondecreasing, convex, and satisfies $h_{v,D}(x)\ge xh_{v,D}(1)$ on $[0,1]$.
--
--   Differences from the source:
--   - encoding: real expectations and price suprema → nonnegative Lebesgue integrals followed by the finite real value; reason: prevents non-integrability from defaulting to zero
--   - reading: Assumption 1: v affine and increasing in quality → v affine and non-decreasing in quality (IsLinearValuation); reason: the paper uses theta(1-omega)+omega (Example 4.3, Lemma 4.3, Theorem C.1) and theta*omega+theta (footnote 6) as linear valuations, and both are constant in quality at a boundary type
-- source:
--   arXiv:2602.01066v1, Lemma 4.1, p. 16 (PDF 16)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open MeasureTheory

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma 4.1 (p. 16). -/
theorem lemma_4_1 (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) :
    (∀ x, 0 ≤ postedPriceRevenueReal v D x) ∧
      Monotone (postedPriceRevenueReal v D) ∧
      ConvexQuality (postedPriceRevenueReal v D) ∧
      ∀ x : Quality,
        (x : ℝ) * postedPriceRevenueReal v D qOne ≤ postedPriceRevenueReal v D x := by sorry

end QuantileDisclosure
