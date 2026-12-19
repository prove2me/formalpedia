-- Prove2me | Theorems.hex_8d.hex_12.Thm_InterviewSched_lemma_20
-- name    : InterviewSched.lemma_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:39.395227+00:00
-- url     : https://prove2.me/theorems/8d120c3c-b0bd-539b-842d-c05eebc0e6e7
-- title:
--   Lemma 20 — If ai and pj interview in iteration t and interim like each other, then iteration t + 1 exists and in it ai proposes to pj and pj accepts.
-- statement:
--   Lemma 20 (arXiv:2602.20358v2, p. 22). Positions view applicants as ex-ante equivalent. If the interview conducted in iteration `t` is `(a_i, p_j)` and they interim like each other, then in iteration `t + 1` applicant `a_i` proposes to `p_j` and `p_j` accepts.
--
--   Differences from the source:
--   - reading: "at iteration t they have met for an interview ((ai, pj) ∈ Zt)" → the interview of (a_i, p_j) is conducted in iteration t (alg1Info t = interview), and "like" is evaluated on Z_t; reason: the proof of Lemma 20: "Since pj agreed to interview in iteration t"
-- source:
--   arXiv:2602.20358v2, Lemma 20, p. 22 (PDF 22)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 20 (p. 22). Positions view applicants as ex-ante equivalent. If the interview conducted in
iteration `t` is `(a_i, p_j)` and they interim like each other, then in iteration `t + 1` applicant
`a_i` proposes to `p_j` and `p_j` accepts. -/
theorem lemma_20 {n m : ℕ} (I : Instance n m) (hI : I.PositionsExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (i : Fin n) (j : Fin m) (ht : Alg1InterviewAt I ω t i j)
    (hlike : LikeEachOther I ω (alg1Trace I ω t).Z i j) :
    alg1Info I ω (t + 1) = some ⟨i, j, Act.proposalAccepted⟩ := by sorry

end InterviewSched
