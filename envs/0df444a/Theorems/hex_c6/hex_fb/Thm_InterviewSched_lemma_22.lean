-- Prove2me | Theorems.hex_c6.hex_fb.Thm_InterviewSched_lemma_22
-- name    : InterviewSched.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:38.480837+00:00
-- url     : https://prove2.me/theorems/c6fb15cb-2cb4-5009-998c-875e5a0743d7
-- title:
--   Lemma 22 — If ai interviews pj in iteration t and interim likes pj, then at t + 1 she proposes to pj; if pj is unmatched it accepts.
-- statement:
--   Lemma 22 (arXiv:2602.20358v2, p. 24). Bilaterally ex-ante equivalent instance. If the interview of iteration `t` is `(a_i, p_j)` and `a_i` interim likes `p_j`, then in iteration `t + 1` applicant `a_i` proposes to `p_j`; if moreover `p_j` is unmatched, it accepts.
--
--   Differences from the source:
--   - reading: "at iteration t they have met for an interview ((ai, pj) ∈ Zt)" → the interview of (a_i, p_j) is conducted in iteration t (alg1Info t = interview), and "like" is evaluated on Z_t; reason: the proof of Lemma 20: "Since pj agreed to interview in iteration t"
--   - reading: "Moreover, if pj is unmatched, it will accept the proposal" → if p_j is unmatched in the state after iteration t (the start of iteration t + 1), iteration t + 1 is an accepted proposal of a_i to p_j; reason: the proposal is made in iteration t + 1
-- source:
--   arXiv:2602.20358v2, Lemma 22, p. 24 (PDF 24)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 22 (p. 24). Bilaterally ex-ante equivalent instance. If the interview of iteration `t` is
`(a_i, p_j)` and `a_i` interim likes `p_j`, then in iteration `t + 1` applicant `a_i` proposes to
`p_j`; if moreover `p_j` is unmatched, it accepts. -/
theorem lemma_22 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (i : Fin n) (j : Fin m) (ht : Alg1InterviewAt I ω t i j)
    (hlike : LikesApp I ω (alg1Trace I ω t).Z i j) :
    (∃ e, alg1Info I ω (t + 1) = some e ∧ e.app = i ∧ e.pos = j ∧ e.IsProposal) ∧
      (partner (alg1Trace I ω t).μ j = none →
        alg1Info I ω (t + 1) = some ⟨i, j, Act.proposalAccepted⟩) := by sorry

end InterviewSched
