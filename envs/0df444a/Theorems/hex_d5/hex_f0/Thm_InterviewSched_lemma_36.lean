-- Prove2me | Theorems.hex_d5.hex_f0.Thm_InterviewSched_lemma_36
-- name    : InterviewSched.lemma_36
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:37.991646+00:00
-- url     : https://prove2.me/theorems/d5f06faa-395c-51be-a84f-a1a07fcdbb12
-- title:
--   Lemma 36 — n ≤ m < n + ⌈10 log₂ n⌉ − 1 ⇒ E[# interviews of Algorithm 1] ≤ 2n + O(log³ n).
-- statement:
--   Lemma 36 (arXiv:2602.20358v2, p. 35). For bilaterally ex-ante equivalent instances with `n + ⌈10 log₂ n⌉ − 1 > m ≥ n`, the expected number of interviews of Algorithm 1 is `2n + O(log³ n)` (an upper bound; `C` and `N` uniform in `m` and the instance).
--
--   Differences from the source:
--   - reading: "E[number of interviews] is 2·n + O(log³ n)" → ∃ C > 0, ∃ N, ∀ n ≥ N, ∀ m with n ≤ m < n + ⌈10 log₂ n⌉ − 1, every instance of the class: E[number of interviews] ≤ 2n + C·(log₂ n)³; reason: upper-bound reading used by the proofs (Lemmas 36-37 bound E[Y] from above; p. 3 "the upper bound of about 2 interviews per applicant"); C and N uniform in m and the instance; log base 2 (footnote 5)
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Lemma 36, p. 35 (PDF 35)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 36 (p. 35). For bilaterally ex-ante equivalent instances with `n + ⌈10 log₂ n⌉ − 1 > m ≥ n`,
the expected number of interviews of Algorithm 1 is `2n + O(log³ n)` (an upper bound; `C` and `N`
uniform in `m` and the instance). -/
theorem lemma_36 :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m → m + 1 < n + kLog n →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      Measurable (fun ω => (alg1 I ω).Z.card) ∧
        ∫⁻ ω, ((alg1 I ω).Z.card : ℝ≥0∞) ∂I.law ≤
          ENNReal.ofReal (2 * n + C * Real.logb 2 n ^ 3) := by sorry

end InterviewSched
