-- Prove2me | Theorems.hex_99.hex_50.Thm_InterviewSched_corollary_39_1
-- name    : InterviewSched.corollary_39_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:25.156547+00:00
-- url     : https://prove2.me/theorems/9950cd90-b337-5295-9c28-15a9071b8c84
-- title:
--   Corollary 39.1 (corrected: "after at most k") — Non-k-bad (for Algorithm 2's run) ⇒ Phase 1 ends within k iterations.
-- statement:
--   Corollary 39.1 (arXiv:2602.20358v2, p. 41). Bilaterally ex-ante equivalent, `m ≥ n`. If the realization is not k-bad (for Algorithm 2's run), Phase 1 terminates after at most `k` iterations.
--
--   Differences from the source:
--   - reading: standing assumptions of Section 4 / Appendix B: bilaterally ex-ante equivalent, m ≥ n → hypotheses BilaterallyExAnteEquiv and n ≤ m; reason: the section preamble states them (p. 16, p. 39)
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - correction: "Phase 1 terminates after most k iterations" → at most k iterations; reason: typo: "after most" for "after at most" (Lemma 14, which the proof invokes)
-- source:
--   arXiv:2602.20358v2, Corollary 39.1, p. 41 (PDF 41)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 39.1 (p. 41). Bilaterally ex-ante equivalent, `m ≥ n`. If the realization is not
k-bad (for Algorithm 2's run), Phase 1 terminates after at most `k` iterations. -/
theorem corollary_39_1 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hgood : ¬ Alg2KBad I ω sel (alg2K n m)) :
    (alg2 I ω sel).phase1Iterations ≤ alg2K n m := by sorry

end InterviewSched
