-- Prove2me | Theorems.hex_a0.hex_4b.Thm_QuantileDisclosure_lemma_4_4
-- name    : QuantileDisclosure.lemma_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:27.329667+00:00
-- url     : https://prove2.me/theorems/a04bde8e-9520-51c5-9d9b-2b6c0085b740
-- title:
--   Lemma 4.4 — scale normalization
-- statement:
--   For all probability laws $F,G$ on $[0,1]$, the supremum of $E_Fh/E_Gh$ over $\mathcal H$ equals the supremum over $\mathcal H_1$.
--
--   Differences from the source:
--   - encoding: nonnegative real ratios with an implicit zero convention → $\mathbb R_{\ge0}\cup\{\infty\}$ ratios with $0/0=0$; reason: zero instances do not affect either supremum
-- source:
--   arXiv:2602.01066v1, Lemma 4.4, p. 21 (PDF 21)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open MeasureTheory

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma 4.4 (p. 21). -/
theorem lemma_4_4 (F G : ProbabilityMeasure Quality) :
    (⨆ h : Quality → ℝ, ⨆ _hh : h ∈ H,
      directExpectation F h / directExpectation G h) =
    (⨆ h : Quality → ℝ, ⨆ _hh : h ∈ H1,
      directExpectation F h / directExpectation G h) := by sorry

end QuantileDisclosure
