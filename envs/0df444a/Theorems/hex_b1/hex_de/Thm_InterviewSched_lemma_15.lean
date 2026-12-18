-- Prove2me | Theorems.hex_b1.hex_de.Thm_InterviewSched_lemma_15
-- name    : InterviewSched.lemma_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:36.855601+00:00
-- url     : https://prove2.me/theorems/b1dec222-9437-5f4a-b369-c04b36ae5f43
-- title:
--   Lemma 15 — m ≥ n: E[rounds of Algorithm 2] = O(log³ n); for m ≥ n + ⌈10 log₂ n⌉ it is at most 4 + log₂ n.
-- statement:
--   Lemma 15 (arXiv:2602.20358v2, p. 17). For bilaterally ex-ante equivalent instances with `m ≥ n`, the expected number of interview rounds of Algorithm 2 is `O(log³ n)`; moreover, when `m ≥ n + ⌈10 log₂ n⌉` it is at most `4 + log₂ n`.
--
--   Differences from the source:
--   - reading: "expected number of interview rounds is O(log³ n)" → ∃ C > 0, ∃ N, ∀ n ≥ N, ∀ m with n ≤ m, every instance and selector: E[rounds] ≤ C·(log₂ n)³; reason: O(·) as an upper bound with constants uniform in m, the instance and the selector; log base 2
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Lemma 15, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 15 (p. 17). For bilaterally ex-ante equivalent instances with `m ≥ n`, the expected number of
interview rounds of Algorithm 2 is `O(log³ n)`; moreover, when `m ≥ n + ⌈10 log₂ n⌉` it is at most
`4 + log₂ n`. -/
theorem lemma_15 :
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).rounds) ∧
        ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (C * Real.logb 2 n ^ 3)) ∧
    (∀ (n m : ℕ), n + kLog n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).rounds) ∧
        ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (4 + Real.logb 2 n)) := by sorry

end InterviewSched
