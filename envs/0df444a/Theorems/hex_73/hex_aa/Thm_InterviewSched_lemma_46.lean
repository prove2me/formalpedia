-- Prove2me | Theorems.hex_73.hex_aa.Thm_InterviewSched_lemma_46
-- name    : InterviewSched.lemma_46
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:53.496322+00:00
-- url     : https://prove2.me/theorems/73aac164-a3d8-5403-8098-b31445a1f379
-- title:
--   Lemma 46 — n ≤ m < n + ⌈10 log₂ n⌉ − 1 ⇒ E[# interviews of Algorithm 2] ≤ 2n + O(log³ n).
-- statement:
--   Lemma 46 (arXiv:2602.20358v2, p. 46). For bilaterally ex-ante equivalent instances with `n + ⌈10 log₂ n⌉ − 1 > m ≥ n`, the expected number of interviews of Algorithm 2 is `2n + O(log³ n)`.
--
--   Differences from the source:
--   - reading: "E[number of interviews] is 2·n + O(log³ n)" → ∃ C > 0, ∃ N, ∀ n ≥ N, ∀ m with n ≤ m < n + ⌈10 log₂ n⌉ − 1, every instance of the class: E[number of interviews] ≤ 2n + C·(log₂ n)³; reason: upper-bound reading used by the proofs (Lemmas 36-37 bound E[Y] from above; p. 3 "the upper bound of about 2 interviews per applicant"); C and N uniform in m and the instance; log base 2 (footnote 5)
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Lemma 46, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 46 (p. 46). For bilaterally ex-ante equivalent instances with `n + ⌈10 log₂ n⌉ − 1 > m ≥ n`,
the expected number of interviews of Algorithm 2 is `2n + O(log³ n)`. -/
theorem lemma_46 :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m → m + 1 < n + kLog n →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).final.Z.card) ∧
        ∫⁻ ω, ((alg2 I ω sel).final.Z.card : ℝ≥0∞) ∂I.law ≤
          ENNReal.ofReal (2 * n + C * Real.logb 2 n ^ 3) := by sorry

end InterviewSched
