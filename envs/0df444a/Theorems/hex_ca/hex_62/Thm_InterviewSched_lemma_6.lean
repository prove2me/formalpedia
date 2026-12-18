-- Prove2me | Theorems.hex_ca.hex_62.Thm_InterviewSched_lemma_6
-- name    : InterviewSched.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:31.710204+00:00
-- url     : https://prove2.me/theorems/ca624e4f-37a3-50b1-9c2e-fc0a0d64ab2b
-- title:
--   Lemma 6 — Positions view applicants as ex-ante equivalent ⇒ E[number of interviews of Algorithm 1] ≤ 4m.
-- statement:
--   Lemma 6 (arXiv:2602.20358v2, p. 9). If the `m` positions view the `n` applicants as ex-ante equivalent, the expected number of interviews of Algorithm 1 is at most `4m` (the count is measurable).
--
--   Differences from the source:
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Lemma 6, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 6 (p. 9). If the `m` positions view the `n` applicants as ex-ante equivalent, the expected
number of interviews of Algorithm 1 is at most `4m` (the count is measurable). -/
theorem lemma_6 {n m : ℕ} (I : Instance n m) (hI : I.PositionsExAnteEquiv) :
    Measurable (fun ω => (alg1 I ω).Z.card) ∧
      ∫⁻ ω, ((alg1 I ω).Z.card : ℝ≥0∞) ∂I.law ≤ 4 * (m : ℝ≥0∞) := by sorry

end InterviewSched
