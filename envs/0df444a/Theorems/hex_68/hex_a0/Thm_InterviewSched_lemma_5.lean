-- Prove2me | Theorems.hex_68.hex_a0.Thm_InterviewSched_lemma_5
-- name    : InterviewSched.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:39.566873+00:00
-- url     : https://prove2.me/theorems/68a08895-779c-53e8-9396-513aedfb905b
-- title:
--   Lemma 5 — Mutual interim liking after an interview at iteration t: ai proposes to pj at t + 1, pj accepts, and pj never interviews again.
-- statement:
--   Lemma 5 (arXiv:2602.20358v2, p. 9). Positions view applicants as ex-ante equivalent. If in iteration `t` the pair `(a_i, p_j)` met for an interview and they interim like each other, then in iteration `t + 1` applicant `a_i` proposes to `p_j` and `p_j` accepts; afterwards `p_j` participates in no further interviews.
--
--   Differences from the source:
--   - reading: "at iteration t they have met for an interview ((ai, pj) ∈ Zt)" → the interview of (a_i, p_j) is conducted in iteration t (alg1Info t = interview), and "like" is evaluated on Z_t; reason: the proof of Lemma 20: "Since pj agreed to interview in iteration t"
--   - reading: "After position pj accepts ai, position pj will refuse to participate in any further interviews" → no iteration after t + 1 is an interview of p_j; reason: the acceptance happens in iteration t + 1
-- source:
--   arXiv:2602.20358v2, Lemma 5, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 5 (p. 9). Positions view applicants as ex-ante equivalent. If in iteration `t` the pair
`(a_i, p_j)` met for an interview and they interim like each other, then in iteration `t + 1`
applicant `a_i` proposes to `p_j` and `p_j` accepts; afterwards `p_j` participates in no further
interviews. -/
theorem lemma_5 {n m : ℕ} (I : Instance n m) (hI : I.PositionsExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (i : Fin n) (j : Fin m) (ht : Alg1InterviewAt I ω t i j)
    (hlike : LikeEachOther I ω (alg1Trace I ω t).Z i j) :
    alg1Info I ω (t + 1) = some ⟨i, j, Act.proposalAccepted⟩ ∧
      ∀ t', t + 1 < t' → ∀ i' : Fin n, ¬ Alg1InterviewAt I ω t' i' j := by sorry

end InterviewSched
