-- Prove2me | Theorems.hex_6a.hex_96.Thm_QuantileDisclosure_lemma_4_7
-- name    : QuantileDisclosure.lemma_4_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:15.927785+00:00
-- url     : https://prove2.me/theorems/6a964d23-726a-5978-a085-a678b3f04603
-- title:
--   Lemma 4.7 — bounds, right derivatives, and absolute continuity
-- statement:
--   Every $h\in\mathcal H_1$ lies between $x$ and $1$, has a nondecreasing right derivative in $[0,1]$ on $[0,1)$, is absolutely continuous, and satisfies $h(x)-h(0)=\int_0^x h'_+(t)dt$.
--
--   Differences from the source:
--   - encoding: right derivative on the interval → derivative within $[x,\infty)$ of the constant extension; reason: this is the same one-sided derivative on $[0,1)$
-- source:
--   arXiv:2602.01066v1, Lemma 4.7, pp. 22-23 (PDF 22-23)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open MeasureTheory Set
open scoped Interval

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma 4.7 (pp. 22--23), all three clauses. -/
theorem lemma_4_7 (h : Quality → ℝ) (hh : h ∈ H1) :
    (∀ x : Quality, (x : ℝ) ≤ h x ∧ h x ≤ 1) ∧
    (∀ x : Quality, (x : ℝ) < 1 →
      DifferentiableWithinAt ℝ (qualityExtension h) (Set.Ici (x : ℝ)) (x : ℝ)) ∧
    MonotoneOn (rightDeriv h) (Set.Ico 0 1) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ rightDeriv h x ∧ rightDeriv h x ≤ 1) ∧
    AbsolutelyContinuousOnInterval (qualityExtension h) 0 1 ∧
    ∀ x : Quality,
      h x - h qZero = ∫ t in (0 : ℝ)..(x : ℝ), rightDeriv h t := by sorry

end QuantileDisclosure
