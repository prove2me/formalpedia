-- Prove2me | Theorems.hex_b4.hex_6e.Thm_InterviewSched_lemma_25
-- name    : InterviewSched.lemma_25
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:17.779614+00:00
-- url     : https://prove2.me/theorems/b46eace3-321d-5f1b-9ff1-27a51dd59340
-- title:
--   Lemma 25 (corrected: k ≤ m + 1 added) — Under k-eventual-happiness, before t0 every proposal is to a position the proposer interim likes.
-- statement:
--   Lemma 25 (arXiv:2602.20358v2, p. 25). Bilaterally ex-ante equivalent, `m ≥ n`, `1 ≤ k ≤ m + 1`. Under k-eventual-happiness for applicants, before `t₀` an unmatched applicant never proposes to a position she does not interim like.
--
--   Differences from the source:
--   - reading: standing assumptions of Section A.3: bilaterally ex-ante equivalent, m ≥ n; k ∈ ℕ → hypotheses BilaterallyExAnteEquiv, n ≤ m, 1 ≤ k; reason: the section preamble (p. 23) states them; k = 0 makes Definition 3.2 unsatisfiable at t = 0
--   - reading: "before time t₀" / "until iteration t₀" / "from t₀ onward" → BeforeT0: iterations t < t₀ (every iteration if t₀ is undefined); FromT0: iterations t ≥ t₀; reason: Definition 3.3 (t₀ undefined when never reached) and the split Y = Y₁ + Y₂ in the proof of Lemma 36
--   - correction: k ∈ ℕ arbitrary (no upper bound on k) → hypothesis k ≤ m + 1; reason: for k ≥ m + 2 the transition point is never reached (Definition 3.3: "if k > m … this point is never reached") and k-eventual-happiness holds vacuously, so "before t₀" is the whole run and the printed claim fails: n = m = 2, k = 4: v(a1,p1), v(a1,p2) < V; a1 interviews p1, p2 and proposes in iteration 3 to the better of the two, which she does not like (DISPROOF.md §4); k ≤ m + 1 excludes exactly these k (k = m + 1 gives t₀ = 1); the proofs use "at least k unmatched positions before t₀" and Lemma 32 (k ≤ m)
-- source:
--   arXiv:2602.20358v2, Lemma 25, p. 25 (PDF 25)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 25 (p. 25), corrected. Bilaterally ex-ante equivalent, `m ≥ n`, `1 ≤ k ≤ m + 1`. Under k-eventual-happiness for
applicants, before `t₀` an unmatched applicant never proposes to a position she does not interim
like. -/
theorem lemma_25 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m + 1) (ω : ValueTable n m) (hD : Alg1HappyApplicants I ω k) :
    ∀ t (e : StepInfo n m), alg1Info I ω t = some e → BeforeT0 (alg1T0 I ω k) t →
      e.IsProposal → LikesApp I ω (alg1Trace I ω (t - 1)).Z e.app e.pos := by sorry

end InterviewSched
