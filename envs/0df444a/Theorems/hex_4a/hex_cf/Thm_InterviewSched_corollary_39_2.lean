-- Prove2me | Theorems.hex_4a.hex_cf.Thm_InterviewSched_corollary_39_2
-- name    : InterviewSched.corollary_39_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:22.0467+00:00
-- url     : https://prove2.me/theorems/4acf0ae5-07ba-52ca-9fb5-b7615cca5c64
-- title:
--   Corollary 39.2 — k-eventual-happiness for Algorithm 2's run ⇒ the Phase-3 fallback is never entered.
-- statement:
--   Corollary 39.2 (arXiv:2602.20358v2, p. 41). Bilaterally ex-ante equivalent, `m ≥ n`. If k-eventual-happiness for applicants holds for Algorithm 2's run, Algorithm 2 does not reach Phase 3.
--
--   Differences from the source:
--   - reading: standing assumptions of Section 4 / Appendix B: bilaterally ex-ante equivalent, m ≥ n → hypotheses BilaterallyExAnteEquiv and n ≤ m; reason: the section preamble states them (p. 16, p. 39)
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
-- source:
--   arXiv:2602.20358v2, Corollary 39.2, p. 41 (PDF 41)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 39.2 (p. 41). Bilaterally ex-ante equivalent, `m ≥ n`. If k-eventual-happiness for
applicants holds for Algorithm 2's run, Algorithm 2 does not reach Phase 3. -/
theorem corollary_39_2 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hD : Alg2HappyApplicants I ω sel (alg2K n m)) :
    ¬ (alg2 I ω sel).ReachedPhase3 := by sorry

end InterviewSched
