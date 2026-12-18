-- Prove2me | Theorems.hex_a6.hex_6e.Thm_InterviewSched_lemma_45
-- name    : InterviewSched.lemma_45
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:41.874167+00:00
-- url     : https://prove2.me/theorems/a66ea65e-10e9-5bc7-b07f-6108666ed3e4
-- title:
--   Lemma 45 (corrected: ≤ 2n instead of = 2n) — E[# Phase-1 interviews of Algorithm 2 | k-eventual-happiness] ≤ 2n (printed 'is 2n'; read as Lemma 7's 'at most 2n').
-- statement:
--   Lemma 45 (arXiv:2602.20358v2, p. 46). Bilaterally ex-ante equivalent, `m ≥ n`. Conditioned on k-eventual happiness for applicants (`D`) for Algorithm 2's run, the expected number of Phase-1 interviews is at most `2n` (printed "is 2n"; "coincides with Lemma 7"), stated as `E[Y₁ · 1_D] ≤ 2n · Pr(D)`.
--
--   Differences from the source:
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - correction: "the expected number of interviews conducted in Phase 1 is 2n" → ≤ 2n; reason: an equality is false (under D each applicant of A′ has a truncated-geometric number of interviews with conditional mean below 2, and |A′| ≤ n); "This statement coincides with Lemma 7", whose statement is "at most 2n", identifies the intended claim
--   - reading: "when k-eventual-happiness holds …, the expected number of interviews conducted in Phase 1 is at most 2n" → ∫⁻_D Y dμ ≤ 2n·μ(D), D the event of k-eventual-happiness for applicants; reason: this is E[Y | D] ≤ X without a division (x/0 = 0 in Lean); the proofs use it as E[Y | D]
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Lemma 45, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 45 (p. 46), corrected. Bilaterally ex-ante equivalent, `m ≥ n`. Conditioned on k-eventual
happiness for applicants (`D`) for Algorithm 2's run, the expected number of Phase-1 interviews is at
most `2n` (printed "is 2n"; "coincides with Lemma 7"), stated as `E[Y₁ · 1_D] ≤ 2n · Pr(D)`. -/
theorem lemma_45 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) :
    Measurable (fun ω => (alg2 I ω sel).phase1Interviews) ∧ MeasurableSet {ω | Alg2HappyApplicants I ω sel (alg2K n m)} ∧
      ∫⁻ ω in {ω | Alg2HappyApplicants I ω sel (alg2K n m)}, ((alg2 I ω sel).phase1Interviews : ℝ≥0∞) ∂I.law ≤
        2 * (n : ℝ≥0∞) * I.law {ω | Alg2HappyApplicants I ω sel (alg2K n m)} := by sorry

end InterviewSched
