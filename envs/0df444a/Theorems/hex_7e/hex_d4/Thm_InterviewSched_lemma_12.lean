-- Prove2me | Theorems.hex_7e.hex_d4.Thm_InterviewSched_lemma_12
-- name    : InterviewSched.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:40.898035+00:00
-- url     : https://prove2.me/theorems/7ed45ab0-660b-5f29-a09c-73f5059f0828
-- title:
--   Lemma 12 — Algorithm 2 terminates with an interim-stable matching on every input (m ≥ n) and every realization.
-- statement:
--   Lemma 12 (arXiv:2602.20358v2, p. 15). For every input instance (`m ≥ n`, priors arbitrary) and every choice of maximum matchings in Subroutine 3, Algorithm 2 terminates with an interim-stable matching.
--
--   Differences from the source:
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: "terminates" → Alg2Run.Terminated (each phase stops within its step budget); reason: explicit termination of Phases 1-3
-- source:
--   arXiv:2602.20358v2, Lemma 12, p. 15 (PDF 15)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 12 (p. 15). For every input instance (`m ≥ n`, priors arbitrary) and every choice of maximum
matchings in Subroutine 3, Algorithm 2 terminates with an interim-stable matching. -/
theorem lemma_12 {n m : ℕ} (I : Instance n m) (hnm : n ≤ m) (sel : Selector n m)
    (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) :
    Alg2Run.Terminated I ω (alg2 I ω sel) ∧ IsInterimStable I ω (alg2 I ω sel).final.Z (alg2 I ω sel).final.μ := by sorry

end InterviewSched
