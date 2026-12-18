-- Prove2me | Theorems.hex_b7.hex_85.Thm_QuantileDisclosure_corollary_3_5
-- name    : QuantileDisclosure.corollary_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:32.228382+00:00
-- url     : https://prove2.me/theorems/b785a2e2-0119-5421-bb5d-1eefdc1aac45
-- title:
--   Corollary 3.5 — uniform profile and universal factor two
-- statement:
--   The uniform profile is valid and has exact worst-case ratio $1+1/K$. Every K-quantile partition has ratio at most two.
--
--   Differences from the source:
--   - encoding: printed quantile kernel conditions → the comonotone generalized-inverse policy; reason: the latter is the policy used in the proof
--   - reading: Assumption 1: v affine and increasing in quality → v affine and non-decreasing in quality (IsLinearValuation); reason: the paper uses theta(1-omega)+omega (Example 4.3, Lemma 4.3, Theorem C.1) and theta*omega+theta (footnote 6) as linear valuations, and both are constant in quality at a boundary type
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
--   - encoding: real ratios Opt/Rev (or E_F h / E_G h) with an implicit zero convention → ratios in [0,infinity] with 0/0 = 0; reason: zero instances have numerator and denominator both zero and do not affect any supremum or infimum here
-- source:
--   arXiv:2602.01066v1, Corollary 3.5, p. 13 (PDF 13)

import Definitions.hex_e7.hex_2b.Def_QuantileDisclosure_Fixed

open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Corollary 3.5 (p. 13), both clauses. -/
theorem corollary_3_5 (K : ℕ) (hK : 0 < K) :
    IsQuantileProfile K (uniformProfile K) ∧
    (∀ Φ : DisclosurePolicy, IsKQuantilePolicy hK (uniformProfile K) Φ →
      worstCaseRatio Φ = ENNReal.ofReal (1 + 1 / (K : ℝ))) ∧
    ∀ (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
      IsKQuantilePolicy hK Q Φ → worstCaseRatio Φ ≤ 2 := by sorry

end QuantileDisclosure
