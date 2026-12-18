-- Prove2me | Theorems.hex_b0.hex_35.Thm_InterviewSched_corollary_39_6
-- name    : InterviewSched.corollary_39_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:48.122091+00:00
-- url     : https://prove2.me/theorems/b0350ef5-3447-5e0f-9245-1ca1497cda35
-- title:
--   Corollary 39.6 — Algorithm 2, non-k-bad: after an interview that ai interim likes, her next proposal is to pj, accepted if pj is unmatched.
-- statement:
--   Corollary 39.6 (arXiv:2602.20358v2, p. 42). Bilaterally ex-ante equivalent, `m ≥ n`, realization not k-bad. If `a_i` and `p_j` interview and `a_i` interim likes `p_j`, then `a_i`'s next proposal is to `p_j`, and if `p_j` is unmatched at that moment it accepts (Lemma 22 for Algorithm 2).
--
--   Differences from the source:
--   - reading: standing assumptions of Section 4 / Appendix B: bilaterally ex-ante equivalent, m ≥ n → hypotheses BilaterallyExAnteEquiv and n ≤ m; reason: the section preamble states them (p. 16, p. 39)
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: an iteration of Algorithm 2 (parallel interviews, then a DA step) → events of Algorithm 2's log: each interview and each proposal is one event with the states before and after it; "next proposal" = the first later proposal event of that applicant; reason: makes "at that moment" and "next proposal" precise; Phase-2 events are exactly Algorithm 1's iterations
-- source:
--   arXiv:2602.20358v2, Corollary 39.6, p. 42 (PDF 42)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 39.6 (p. 42). Bilaterally ex-ante equivalent, `m ≥ n`, realization not k-bad. If
`a_i` and `p_j` interview and `a_i` interim likes `p_j`, then `a_i`'s next proposal is to `p_j`, and
if `p_j` is unmatched at that moment it accepts (Lemma 22 for Algorithm 2). -/
theorem corollary_39_6 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hgood : ¬ Alg2KBad I ω sel (alg2K n m)) :
    ∀ (t : ℕ) (e : Entry n m) (i : Fin n) (j : Fin m), (alg2 I ω sel).entry t = some e →
      e.info = ⟨i, j, Act.interview⟩ → LikesApp I ω e.after.Z i j →
      ∃ (t' : ℕ) (e' : Entry n m), t < t' ∧ (alg2 I ω sel).entry t' = some e' ∧
        e'.info.app = i ∧ e'.info.pos = j ∧ e'.info.IsProposal ∧
        (∀ t'', t < t'' → t'' < t' → ∀ e'' : Entry n m, (alg2 I ω sel).entry t'' = some e'' →
          e''.info.app = i → ¬ e''.info.IsProposal) ∧
        (partner e'.before.μ j = none → e'.info.act = Act.proposalAccepted) := by sorry

end InterviewSched
