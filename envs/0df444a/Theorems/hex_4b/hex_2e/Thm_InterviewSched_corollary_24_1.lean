-- Prove2me | Theorems.hex_4b.hex_2e.Thm_InterviewSched_corollary_24_1
-- name    : InterviewSched.corollary_24_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:17.850768+00:00
-- url     : https://prove2.me/theorems/4b2e501b-1078-516d-a629-cafff3c86eaa
-- title:
--   Corollary 24.1 (corrected: k ≤ m + 1 added) — Under k-eventual-happiness, before t0 every selected applicant gets matched to the first position she interim likes and stays there until t0.
-- statement:
--   Corollary 24.1 (arXiv:2602.20358v2, p. 25). Bilaterally ex-ante equivalent, `m ≥ n`, `1 ≤ k ≤ m + 1`. Under k-eventual-happiness for applicants, until `t₀` every selected applicant is tentatively matched to the first position she interim likes and stays matched to it until `t₀`: if her first liked interview, with `p_j`, is in iteration `t < t₀`, then iteration `t + 1` is her accepted proposal to `p_j`, and she is matched to `p_j` in every state `s_s` with `t + 1 ≤ s < t₀`.
--
--   Differences from the source:
--   - reading: standing assumptions of Section A.3: bilaterally ex-ante equivalent, m ≥ n; k ∈ ℕ → hypotheses BilaterallyExAnteEquiv, n ≤ m, 1 ≤ k; reason: the section preamble (p. 23) states them; k = 0 makes Definition 3.2 unsatisfiable at t = 0
--   - reading: "before time t₀" / "until iteration t₀" / "from t₀ onward" → BeforeT0: iterations t < t₀ (every iteration if t₀ is undefined); FromT0: iterations t ≥ t₀; reason: Definition 3.3 (t₀ undefined when never reached) and the split Y = Y₁ + Y₂ in the proof of Lemma 36
--   - reading: "is tentatively matched to the first position that she interim likes, and she stays matched to her until t₀" → if her first liked interview is with p_j in iteration t < t₀, iteration t + 1 is her accepted proposal to p_j and µ(a_i) = p_j in every state s_s with t + 1 ≤ s < t₀ (the state at the start of iteration t₀ included); reason: the match is formed in the iteration after the interview (Lemma 22); applicants never selected before t₀ are not covered
--   - correction: k ∈ ℕ arbitrary (no upper bound on k) → hypothesis k ≤ m + 1; reason: for k ≥ m + 2 the transition point is never reached (Definition 3.3: "if k > m … this point is never reached") and k-eventual-happiness holds vacuously, so "before t₀" is the whole run and the printed claim fails: n = m = 2, k = 4: as for Lemma 24, with moreover v(a2,p1) > V and u(p1,a2) > u(p1,a1); a2 displaces a1 from p1 (her first liked position) in iteration 5 (DISPROOF.md §4); k ≤ m + 1 excludes exactly these k (k = m + 1 gives t₀ = 1); the proofs use "at least k unmatched positions before t₀" and Lemma 32 (k ≤ m)
-- source:
--   arXiv:2602.20358v2, Corollary 24.1, p. 25 (PDF 25)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 24.1 (p. 25), corrected. Bilaterally ex-ante equivalent, `m ≥ n`, `1 ≤ k ≤ m + 1`. Under k-eventual-happiness for
applicants, until `t₀` every selected applicant is tentatively matched to the first position she
interim likes and stays matched to it until `t₀`: if her first liked interview, with `p_j`, is in
iteration `t < t₀`, then iteration `t + 1` is her accepted proposal to `p_j`, and she is matched to
`p_j` in every state `s_s` with `t + 1 ≤ s < t₀`. -/
theorem corollary_24_1 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m + 1) (ω : ValueTable n m) (hD : Alg1HappyApplicants I ω k)
    (t : ℕ) (i : Fin n) (j : Fin m) (ht : Alg1InterviewAt I ω t i j)
    (hbefore : BeforeT0 (alg1T0 I ω k) t) (hlike : LikesApp I ω (alg1Trace I ω t).Z i j)
    (hfirst : ∀ t' < t, ∀ j' : Fin m, Alg1InterviewAt I ω t' i j' →
      ¬ LikesApp I ω (alg1Trace I ω t').Z i j') :
    alg1Info I ω (t + 1) = some ⟨i, j, Act.proposalAccepted⟩ ∧
      ∀ s, t + 1 ≤ s → BeforeT0 (alg1T0 I ω k) s → (alg1Trace I ω s).μ i = some j := by sorry

end InterviewSched
