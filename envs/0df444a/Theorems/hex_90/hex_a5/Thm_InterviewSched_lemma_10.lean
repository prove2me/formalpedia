-- Prove2me | Theorems.hex_90.hex_a5.Thm_InterviewSched_lemma_10
-- name    : InterviewSched.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:03.012135+00:00
-- url     : https://prove2.me/theorems/90a581e8-9385-5fd9-81a8-eeb298203764
-- title:
--   Lemma 10 — m ≥ n: E[# interviews of Algorithm 1] ≤ 2n + O(log³ n), and w.p. 1 − O(n⁻³) every agent has O(log n) interviews.
-- statement:
--   Lemma 10 (arXiv:2602.20358v2, p. 12). For bilaterally ex-ante equivalent instances with `m ≥ n`, the expected number of interviews of Algorithm 1 is `2n + O(log³ n)`; moreover, with probability `1 − O(n⁻³)` every agent conducts at most `O(log n)` interviews.
--
--   Differences from the source:
--   - reading: "E[number of interviews] is 2·n + O(log³ n)" → ∃ C > 0, ∃ N, ∀ n ≥ N, ∀ m with n ≤ m, every instance of the class: E[number of interviews] ≤ 2n + C·(log₂ n)³; reason: upper-bound reading used by the proofs (Lemmas 36-37 bound E[Y] from above; p. 3 "the upper bound of about 2 interviews per applicant"); C and N uniform in m and the instance; log base 2 (footnote 5)
--   - reading: "with probability 1 − O(n⁻³), every agent conducts at most O(log n) interviews" → ∃ C₁ C₂ > 0, ∃ N, ∀ n ≥ N, ∀ m with n ≤ m, every instance: I.law{every applicant and every position has ≤ C₁·log₂ n interviews in Algorithm 1} ≥ 1 − C₂/n³; reason: the paper's O(·) convention; "agent" means applicant or position (Section 2.1); constants uniform in m and the instance
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Lemma 10, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 10 (p. 12). For bilaterally ex-ante equivalent instances with `m ≥ n`, the expected number
of interviews of Algorithm 1 is `2n + O(log³ n)`; moreover, with probability `1 − O(n⁻³)` every agent
conducts at most `O(log n)` interviews. -/
theorem lemma_10 :
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      Measurable (fun ω => (alg1 I ω).Z.card) ∧
        ∫⁻ ω, ((alg1 I ω).Z.card : ℝ≥0∞) ∂I.law ≤
          ENNReal.ofReal (2 * n + C * Real.logb 2 n ^ 3)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      MeasurableSet {ω | (∀ i : Fin n, (appCount (alg1 I ω).Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin m, (posCount (alg1 I ω).Z j : ℝ) ≤ C₁ * Real.logb 2 n} ∧
        ENNReal.ofReal (1 - C₂ / (n : ℝ) ^ 3) ≤ I.law {ω | (∀ i : Fin n, (appCount (alg1 I ω).Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin m, (posCount (alg1 I ω).Z j : ℝ) ≤ C₁ * Real.logb 2 n}) := by sorry

end InterviewSched
