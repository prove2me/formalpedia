-- Prove2me | Theorems.hex_8e.hex_df.Thm_InterviewSched_lemma_41
-- name    : InterviewSched.lemma_41
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:08.87449+00:00
-- url     : https://prove2.me/theorems/8edf24eb-c3e1-5d5b-ba46-49c19af449a8
-- title:
--   Lemma 41 — Non-k-bad ⇒ Phase 2 has at most k²(k − 1) interviews and hence at most k²(k − 1) rounds.
-- statement:
--   Lemma 41 (arXiv:2602.20358v2, p. 43). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`. If the realization is not k-bad, the number of interviews (and hence of interview rounds) in Phase 2 of Algorithm 2 is at most `k²(k − 1)`.
--
--   Differences from the source:
--   - reading: standing assumptions of Section 4 / Appendix B: bilaterally ex-ante equivalent, m ≥ n → hypotheses BilaterallyExAnteEquiv and n ≤ m; reason: the section preamble states them (p. 16, p. 39)
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - reading: after-t₀ standing assumption → hypothesis m + 1 < n + k (n + k − 1 > m); reason: Remark, p. 25; outside this range Phase 2 has no t₀ analysis
-- source:
--   arXiv:2602.20358v2, Lemma 41, p. 43 (PDF 43)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 41 (p. 43). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`. If the realization is not
k-bad, the number of interviews (and hence of interview rounds) in Phase 2 of Algorithm 2 is at most
`k²(k − 1)`. -/
theorem lemma_41 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hmk : m + 1 < n + alg2K n m) (hgood : ¬ Alg2KBad I ω sel (alg2K n m)) :
    (alg2 I ω sel).phase2Interviews ≤ alg2K n m ^ 2 * (alg2K n m - 1) ∧
      (alg2 I ω sel).phase2Rounds ≤ alg2K n m ^ 2 * (alg2K n m - 1) := by sorry

end InterviewSched
