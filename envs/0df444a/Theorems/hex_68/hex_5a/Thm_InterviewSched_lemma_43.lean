-- Prove2me | Theorems.hex_68.hex_5a.Thm_InterviewSched_lemma_43
-- name    : InterviewSched.lemma_43
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:36.303758+00:00
-- url     : https://prove2.me/theorems/685a7c61-46be-5f4e-9fca-85bfbdd644cd
-- title:
--   Lemma 43 — m ≥ n + k − 1: E[# Phase-1 rounds | k-eventual-happiness] ≤ 3 + log₂ n.
-- statement:
--   Lemma 43 (arXiv:2602.20358v2, p. 44). Bilaterally ex-ante equivalent, `m ≥ n + k − 1`. Conditioned on k-eventual happiness for applicants (`D`) for Algorithm 2's run, Phase 1 takes at most `3 + log₂ n` interview rounds in expectation, stated without division: `E[R · 1_D] ≤ (3 + log₂ n) · Pr(D)`.
--
--   Differences from the source:
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - reading: "when k-eventual-happiness holds …, the expected number of interview rounds of Phase 1 is at most 3 + log₂ n" → ∫⁻_D Y dμ ≤ 3 + log₂ n·μ(D), D the event of k-eventual-happiness for applicants; reason: this is E[Y | D] ≤ X without a division (x/0 = 0 in Lean); the proofs use it as E[Y | D]
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Lemma 43, p. 44 (PDF 44)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 43 (p. 44). Bilaterally ex-ante equivalent, `m ≥ n + k − 1`. Conditioned on k-eventual
happiness for applicants (`D`) for Algorithm 2's run, Phase 1 takes at most `3 + log₂ n` interview
rounds in expectation, stated without division: `E[R · 1_D] ≤ (3 + log₂ n) · Pr(D)`. -/
theorem lemma_43 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hm : n + alg2K n m ≤ m + 1)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) :
    Measurable (fun ω => (alg2 I ω sel).phase1Rounds) ∧ MeasurableSet {ω | Alg2HappyApplicants I ω sel (alg2K n m)} ∧
      ∫⁻ ω in {ω | Alg2HappyApplicants I ω sel (alg2K n m)}, ((alg2 I ω sel).phase1Rounds : ℝ≥0∞) ∂I.law ≤
        ENNReal.ofReal (3 + Real.logb 2 n) * I.law {ω | Alg2HappyApplicants I ω sel (alg2K n m)} := by sorry

end InterviewSched
