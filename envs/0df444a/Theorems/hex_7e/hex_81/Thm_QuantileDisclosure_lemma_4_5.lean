-- Prove2me | Theorems.hex_7e.hex_81.Thm_QuantileDisclosure_lemma_4_5
-- name    : QuantileDisclosure.lemma_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:48.296488+00:00
-- url     : https://prove2.me/theorems/7e81baf3-1a9d-5384-a2f1-90b45d991711
-- title:
--   Lemma 4.5 — unique hinge mixture and extreme points
-- statement:
--   Every $h\in\mathcal H_1$ is represented by a unique probability law $\nu_h$ as $h(x)=\int\max\{c,x\}d\nu_h(c)$, and the extreme points of $\mathcal H_1$ are exactly the hinges.
--
--   Differences from the source:
--   - encoding: $\operatorname{ext}(\mathcal H_1)$ → the defining nontrivial-convex-combination predicate IsExtremeIn; reason: direct expansion of the same notion
-- source:
--   arXiv:2602.01066v1, Lemma 4.5, p. 21 (PDF 21)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open MeasureTheory Set

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma 4.5 (p. 21), unique mixture and extreme points. -/
theorem lemma_4_5 :
    (∀ h : Quality → ℝ, h ∈ H1 →
      ∃! ν : ProbabilityMeasure Quality,
        ∀ x : Quality, h x = ∫ c, hinge c x ∂(ν : Measure Quality)) ∧
    {h : Quality → ℝ | IsExtremeIn H1 h} = Set.range hinge := by sorry

end QuantileDisclosure
