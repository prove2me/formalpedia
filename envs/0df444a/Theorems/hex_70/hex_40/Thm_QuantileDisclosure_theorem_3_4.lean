-- Prove2me | Theorems.hex_70.hex_40.Thm_QuantileDisclosure_theorem_3_4
-- name    : QuantileDisclosure.theorem_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:51.84765+00:00
-- url     : https://prove2.me/theorems/7040f6b0-37d8-50f8-b950-101bc76f4a31
-- title:
--   Theorem 3.4 — exact robust ratio of every quantile profile
-- statement:
--   Every valid K-quantile profile, including profiles with repeated thresholds, has worst-case economic ratio equal to $\max_r(1+(Q_r-Q_{r-1})/(1+\sqrt{1-Q_r})^2)$.
--
--   Differences from the source:
--   - encoding: the printed non-unique kernel conditions → the comonotone generalized-inverse construction; reason: this is the construction used by every proof and is well-defined at atoms
--   - encoding: real nonnegative ratio → extended-nonnegative ratio with $0/0=0$; reason: zero instances do not affect the supremum
--   - reading: Assumption 1: v affine and increasing in quality → v affine and non-decreasing in quality (IsLinearValuation); reason: the paper uses theta(1-omega)+omega (Example 4.3, Lemma 4.3, Theorem C.1) and theta*omega+theta (footnote 6) as linear valuations, and both are constant in quality at a boundary type
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
-- source:
--   arXiv:2602.01066v1, Theorem 3.4, p. 12 (PDF 12)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Theorem 3.4 (p. 12). -/
theorem theorem_3_4 (K : ℕ) (hK : 0 < K) (Q : Fin (K + 1) → ℝ)
    (Φ : DisclosurePolicy) (hΦ : IsKQuantilePolicy hK Q Φ) :
    worstCaseRatio Φ = ENNReal.ofReal (maxBinRatio K Q) := by sorry

end QuantileDisclosure
