-- Prove2me | Theorems.hex_7d.hex_3d.Thm_QuantileDisclosure_lemma_4_6
-- name    : QuantileDisclosure.lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:31.135936+00:00
-- url     : https://prove2.me/theorems/7d3d75f3-f3be-541e-a539-26988fddfdbb
-- title:
--   Lemma 4.6 — reduction to hinge functions
-- statement:
--   For all $F,G$, the supremum of $E_Fh/E_Gh$ over $\mathcal H_1$ equals the supremum over hinges $h_c(x)=\max\{c,x\}$, $c\in[0,1]$.
--
--   Differences from the source:
--   - encoding: nonnegative real ratios with an implicit zero convention → extended-nonnegative ratios with $0/0=0$; reason: zero instances do not affect either supremum
-- source:
--   arXiv:2602.01066v1, Lemma 4.6, p. 21 (PDF 21)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open MeasureTheory

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma 4.6 (p. 21). -/
theorem lemma_4_6 (F G : ProbabilityMeasure Quality) :
    (⨆ h : Quality → ℝ, ⨆ _hh : h ∈ H1,
      directExpectation F h / directExpectation G h) =
    (⨆ c : Quality,
      directExpectation F (hinge c) / directExpectation G (hinge c)) := by sorry

end QuantileDisclosure
