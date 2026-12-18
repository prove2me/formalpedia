-- Prove2me | Theorems.hex_8f.hex_68.Thm_InterviewSched_theorem_1
-- name    : InterviewSched.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:21.293634+00:00
-- url     : https://prove2.me/theorems/8f68a90d-b25f-569a-a707-4c2e28e5b45b
-- title:
--   Theorem 1 — Algorithm 1 always terminates interim stable; in bilaterally ex-ante equivalent markets with m ≥ n its expected number of interviews is at most 2n +…
-- statement:
--   Theorem 1 (arXiv:2602.20358v2, p. 3). Algorithm 1 terminates with an interim-stable matching on every instance; in bilaterally ex-ante equivalent settings with `m ≥ n` its expected number of interviews is `2n + O(log³ n)`, so `2 + o(1)` per applicant; and for every sufficiently large `n`, with probability `1 − O(n⁻³)` every agent participates in at most `O(log n)` interviews.
--
--   Differences from the source:
--   - reading: "There exists an algorithm (Algorithm 1) that …" → the properties are stated about alg1, Algorithm 1 as printed; reason: the existential is witnessed by Algorithm 1 in the source
--   - encoding: "terminates" → Terminates: the run from the empty start has stopped after 2nm + m iterations (and T ≤ 2nm + m); reason: every iteration adds a new interview, a new rejection, or matches an unmatched position; an explicit bound is a stronger form of termination
--   - reading: "E[number of interviews] is 2·n + O(log³ n)" → ∃ C > 0, ∃ N, ∀ n ≥ N, ∀ m with n ≤ m, every instance of the class: E[number of interviews] ≤ 2n + C·(log₂ n)³; reason: upper-bound reading used by the proofs (Lemmas 36-37 bound E[Y] from above; p. 3 "the upper bound of about 2 interviews per applicant"); C and N uniform in m and the instance; log base 2 (footnote 5)
--   - reading: "Thus, its expected number of interviews per applicant is 2 + o(1)" → ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ n, every bilaterally ex-ante equivalent instance: E[interviews] ≤ (2 + ε)·n; reason: o(1) uniform in m and the instance, as the 2n + O(log³ n) bound gives
--   - reading: "with high probability every agent participates in at most O(log n) interviews" → with probability ≥ 1 − C₂/n³ (∃ C₁ C₂ > 0, N), every applicant and position has ≤ C₁·log₂ n interviews; reason: "with high probability" is pinned to 1 − O(n⁻³) by Lemma 10, which the proof of Theorem 1 invokes (p. 12)
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Theorem 1, p. 3 (PDF 3)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Theorem 1 (p. 3; restated p. 10). Algorithm 1 terminates with an interim-stable matching on every
instance; in bilaterally ex-ante equivalent settings with `m ≥ n` its expected number of interviews
is `2n + O(log³ n)`, so `2 + o(1)` per applicant; and for every sufficiently large `n`, with
probability `1 − O(n⁻³)` every agent participates in at most `O(log n)` interviews. -/
theorem theorem_1 :
    (∀ (n m : ℕ) (I : Instance n m) (ω : ValueTable n m),
      Terminates I ω State.empty ∧ IsInterimStable I ω (alg1 I ω).Z (alg1 I ω).μ) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      Measurable (fun ω => (alg1 I ω).Z.card) ∧
        ∫⁻ ω, ((alg1 I ω).Z.card : ℝ≥0∞) ∂I.law ≤
          ENNReal.ofReal (2 * n + C * Real.logb 2 n ^ 3)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
        ∫⁻ ω, ((alg1 I ω).Z.card : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal ((2 + ε) * n)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      MeasurableSet {ω | (∀ i : Fin n, (appCount (alg1 I ω).Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin m, (posCount (alg1 I ω).Z j : ℝ) ≤ C₁ * Real.logb 2 n} ∧
        ENNReal.ofReal (1 - C₂ / (n : ℝ) ^ 3) ≤ I.law {ω | (∀ i : Fin n, (appCount (alg1 I ω).Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin m, (posCount (alg1 I ω).Z j : ℝ) ≤ C₁ * Real.logb 2 n}) := by sorry

end InterviewSched
