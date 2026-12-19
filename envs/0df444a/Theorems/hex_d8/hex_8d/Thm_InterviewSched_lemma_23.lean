-- Prove2me | Theorems.hex_d8.hex_8d.Thm_InterviewSched_lemma_23
-- name    : InterviewSched.lemma_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:03.86254+00:00
-- url     : https://prove2.me/theorems/d88d9b29-b202-5d3d-bb4b-796ec797dc4d
-- title:
--   Lemma 23 — A proposal to a position held by a mutually-liking partner comes from an applicant who does not interim like that position.
-- statement:
--   Lemma 23 (arXiv:2602.20358v2, p. 24). Bilaterally ex-ante equivalent instance. If in iteration `t` applicant `a_{i∗}` proposes to `p_{j∗}` and `p_{j∗}` is currently matched to an applicant with whom it interim likes each other, then `a_{i∗}` does not interim like `p_{j∗}`.
--
--   Differences from the source:
--   - reading: "pj∗ is currently tentatively matched … interim like each other" and "ai∗ does not interim like pj∗" → evaluated in the state at the start of iteration t; reason: the moment of the proposal
-- source:
--   arXiv:2602.20358v2, Lemma 23, p. 24 (PDF 24)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 23 (p. 24). Bilaterally ex-ante equivalent instance. If in iteration `t` applicant
`a_{i∗}` proposes to `p_{j∗}` and `p_{j∗}` is currently matched to an applicant with whom it
interim likes each other, then `a_{i∗}` does not interim like `p_{j∗}`. -/
theorem lemma_23 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (e : StepInfo n m) (a : Fin n) (he : alg1Info I ω t = some e)
    (hprop : e.IsProposal) (hmatch : partner (alg1Trace I ω (t - 1)).μ e.pos = some a)
    (hlike : LikeEachOther I ω (alg1Trace I ω (t - 1)).Z a e.pos) :
    ¬ LikesApp I ω (alg1Trace I ω (t - 1)).Z e.app e.pos := by sorry

end InterviewSched
