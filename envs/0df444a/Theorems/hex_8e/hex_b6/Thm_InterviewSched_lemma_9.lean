-- Prove2me | Theorems.hex_8e.hex_b6.Thm_InterviewSched_lemma_9
-- name    : InterviewSched.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:20.256481+00:00
-- url     : https://prove2.me/theorems/8eb67f00-afc0-5086-8de0-c6304107a93d
-- title:
--   Lemma 9 — For all large n and n ≤ m < n + ⌈10 log₂ n⌉ − 1, with k = ⌈10 log₂ n⌉: P(k-bad realization) ≤ 3/n³.
-- statement:
--   Lemma 9 (arXiv:2602.20358v2, p. 12). For every large enough `n` and `n + ⌈10 log₂ n⌉ − 1 > m ≥ n`, with `k = ⌈10 log₂ n⌉`, the probability of a k-bad realization is at most `3/n³` (every bilaterally ex-ante equivalent instance).
--
--   Differences from the source:
--   - reading: "for every large enough n" → ∃ N, ∀ n ≥ N, uniform in m and in the instance; reason: the proof's threshold depends only on n
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Lemma 9, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 9 (p. 12). For every large enough `n` and `n + ⌈10 log₂ n⌉ − 1 > m ≥ n`, with
`k = ⌈10 log₂ n⌉`, the probability of a k-bad realization is at most `3/n³` (every bilaterally
ex-ante equivalent instance). -/
theorem lemma_9 :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m → m + 1 < n + kLog n → ∀ I : Instance n m,
      I.BilaterallyExAnteEquiv →
      MeasurableSet {ω | Alg1KBad I ω (kLog n)} ∧ I.law {ω | Alg1KBad I ω (kLog n)} ≤ ENNReal.ofReal (3 / (n : ℝ) ^ 3) := by sorry

end InterviewSched
