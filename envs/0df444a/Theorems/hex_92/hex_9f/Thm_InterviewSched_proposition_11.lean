-- Prove2me | Theorems.hex_92.hex_9f.Thm_InterviewSched_proposition_11
-- name    : InterviewSched.proposition_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:32.364482+00:00
-- url     : https://prove2.me/theorems/929f8213-d442-51ca-abc3-e53e8da135d9
-- title:
--   Proposition 11 — In every bilaterally ex-ante equivalent instance, every (adaptive, possibly randomized) interviewing algorithm that never performs more than 2·min{m,…
-- statement:
--   Proposition 11 (arXiv:2602.20358v2, p. 13). In a bilaterally ex-ante equivalent instance with `n` applicants and `m` positions, every adaptive (possibly randomized) interviewing algorithm that on every realization and seed performs at most `2·min{m, n} − 2` interviews outputs a matching that is not interim stable with positive probability (a measurable failure event of positive probability under the product of the value-table law and the seed law).
--
--   Differences from the source:
--   - encoding: "any algorithm" → every AdaptivePolicy with a seed space (S, ν): it chooses the next interview or stops and outputs a matching as a measurable function of the seed and of the results of its conducted interviews; reason: covers deterministic, randomized, adaptive and parallel algorithms (a parallel batch ignores its own results); measurability makes the failure probability defined
--   - reading: "performs no more than 2·min{m, n} − 2 interviews" → pathwise: |Z| + 2 ≤ 2·min m n for every seed and realization; reason: the proof uses the bound pathwise ("contradicts … at most (2 − ε)·c")
--   - encoding: an algorithm outputs a matching → hypothesis: the output is a matching (IsMatching) on every seed and realization; reason: part of what an algorithm for this problem is
--   - encoding: "the probability that the matching is not interim stable is positive" → a measurable set of (realization, seed) pairs inside the failure event has positive (I.law ⊗ ν)-measure; reason: an inner-measure form, at least as strong as positivity of the event's probability
-- source:
--   arXiv:2602.20358v2, Proposition 11, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_cd.hex_9f.Def_InterviewSched_AdaptivePolicy

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Proposition 11 (p. 13). In a bilaterally ex-ante equivalent instance with `n` applicants and `m`
positions, every adaptive (possibly randomized) interviewing algorithm that on every realization and
seed performs at most `2·min{m, n} − 2` interviews outputs a matching that is not interim stable with
positive probability (a measurable failure event of positive probability under the product of the
value-table law and the seed law). -/
theorem proposition_11 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv)
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (A : AdaptivePolicy n m S)
    (hbudget : ∀ s ω, (A.interviews s ω).card + 2 ≤ 2 * min m n)
    (hmatching : ∀ s ω, IsMatching (A.output s ω)) :
    ∃ E : Set (ValueTable n m × S), MeasurableSet E ∧
      E ⊆ {p | ¬ IsInterimStable I p.1 (A.interviews p.2 p.1) (A.output p.2 p.1)} ∧
      0 < (I.law.prod ν) E := by sorry

end InterviewSched
