-- Prove2me | Theorems.hex_87.hex_bd.Thm_InterviewSched_lemma_14
-- name    : InterviewSched.lemma_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:36.001507+00:00
-- url     : https://prove2.me/theorems/87bd28c6-61f8-5e7d-9d50-a3ea1acb2b5d
-- title:
--   Lemma 14 — k-eventual-happiness for Algorithm 2's run ⇒ Phase 1 ends after at most k interview rounds.
-- statement:
--   Lemma 14 (arXiv:2602.20358v2, p. 17). Bilaterally ex-ante equivalent, `m ≥ n`. If k-eventual-happiness for applicants holds throughout Algorithm 2's run, Phase 1 ends (by its loop condition, not the fallback) after at most `k` iterations, hence at most `k` interview rounds.
--
--   Differences from the source:
--   - reading: standing assumptions of Section 4 / Appendix B: bilaterally ex-ante equivalent, m ≥ n → hypotheses BilaterallyExAnteEquiv and n ≤ m; reason: the section preamble states them (p. 16, p. 39)
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - reading: "Phase 1 terminates after at most k interview rounds" → at most k Phase-1 iterations, at most k Phase-1 rounds, and Phase 3 not reached; reason: the proof: every iteration conducts interviews and the loop ends normally
-- source:
--   arXiv:2602.20358v2, Lemma 14, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 14 (p. 17). Bilaterally ex-ante equivalent, `m ≥ n`. If k-eventual-happiness for
applicants holds throughout Algorithm 2's run, Phase 1 ends (by its loop condition, not the
fallback) after at most `k` iterations, hence at most `k` interview rounds. -/
theorem lemma_14 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hD : Alg2HappyApplicants I ω sel (alg2K n m)) :
    (alg2 I ω sel).phase1Iterations ≤ alg2K n m ∧ (alg2 I ω sel).phase1Rounds ≤ alg2K n m ∧
      ¬ (alg2 I ω sel).ReachedPhase3 := by sorry

end InterviewSched
