-- Prove2me | Theorems.hex_91.hex_c0.Thm_InterviewSched_lemma_48
-- name    : InterviewSched.lemma_48
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:57.50048+00:00
-- url     : https://prove2.me/theorems/91c0431f-2eef-5be5-bcbb-ecd2cd32b3f4
-- title:
--   Lemma 48 — m = n: w.p. 1 − O(n⁻³) every agent has O(log n) interviews in Algorithm 2.
-- statement:
--   Lemma 48 (arXiv:2602.20358v2, p. 46). For bilaterally ex-ante equivalent instances with `m = n`, with probability `1 − O(n⁻³)` every agent conducts at most `O(log n)` interviews in Algorithm 2.
--
--   Differences from the source:
--   - reading: "with probability 1 − O(n⁻³), every agent conducts at most O(log n) interviews" → ∃ C₁ C₂ > 0, ∃ N, ∀ n ≥ N, ∀ m with m = n, every instance: I.law{every applicant and every position has ≤ C₁·log₂ n interviews in Algorithm 2} ≥ 1 − C₂/n³; reason: the paper's O(·) convention; "agent" means applicant or position (Section 2.1); constants uniform in m and the instance
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Lemma 48, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 48 (p. 46). For bilaterally ex-ante equivalent instances with `m = n`, with probability
`1 − O(n⁻³)` every agent conducts at most `O(log n)` interviews in Algorithm 2. -/
theorem lemma_48 :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ I : Instance n n, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n n, IsMaxMatchingSelector sel →
      MeasurableSet {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ C₁ * Real.logb 2 n} ∧
        ENNReal.ofReal (1 - C₂ / (n : ℝ) ^ 3) ≤ I.law {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ C₁ * Real.logb 2 n} := by sorry

end InterviewSched
