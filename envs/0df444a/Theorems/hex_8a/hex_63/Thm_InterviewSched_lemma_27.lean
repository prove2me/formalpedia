-- Prove2me | Theorems.hex_8a.hex_63.Thm_InterviewSched_lemma_27
-- name    : InterviewSched.lemma_27
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:10.827836+00:00
-- url     : https://prove2.me/theorems/8a63a185-f87b-5d2a-9b3a-c96dd59b8483
-- title:
--   Lemma 27 — Non-k-bad, t ≥ t0 with Q(t) ≤ k(k − 1): (1) proposals at t go only to liked positions; (2) at a proposal, at least k³ − Q(t) positions do not interim…
-- statement:
--   Lemma 27 (arXiv:2602.20358v2, p. 26). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`, realization not k-bad. For every iteration `t ≥ t₀` with `Q(t) ≤ k(k − 1)`: (1) a proposal in iteration `t` is to a position the proposing applicant interim likes; (2) if iteration `t` is a proposal, then at its beginning at least `k³ − Q(t)` positions are unmatched or do not interim like their match.
--
--   Differences from the source:
--   - reading: the after-t₀ analysis "assume[s] that n + k − 1 > m" (Remark, p. 25) and m ≥ n (Section A.3) → hypotheses n ≤ m, m + 1 < n + k and 1 ≤ k; reason: standing assumptions of Section A.3.3 copied into the statement, not new premises; k ∈ ℕ with the paper's k ≥ 1
--   - reading: "before time t₀" / "until iteration t₀" / "from t₀ onward" → BeforeT0: iterations t < t₀ (every iteration if t₀ is undefined); FromT0: iterations t ≥ t₀; reason: Definition 3.3 (t₀ undefined when never reached) and the split Y = Y₁ + Y₂ in the proof of Lemma 36
--   - encoding: "the number of positions … is at least k³ − Q(t)" → (k : ℤ)³ − Q(t) ≤ that number, counted in the state at the start of iteration t; reason: integer subtraction instead of truncated ℕ subtraction; the proof counts at the proposal
-- source:
--   arXiv:2602.20358v2, Lemma 27, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 27 (p. 26). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`, realization not k-bad.
For every iteration `t ≥ t₀` with `Q(t) ≤ k(k − 1)`: (1) a proposal in iteration `t` is to a
position the proposing applicant interim likes; (2) if iteration `t` is a proposal, then at its
beginning at least `k³ − Q(t)` positions are unmatched or do not interim like their match. -/
theorem lemma_27 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hmk : m + 1 < n + k) (ω : ValueTable n m) (hgood : ¬ Alg1KBad I ω k) :
    ∀ t (e : StepInfo n m), FromT0 (alg1T0 I ω k) t → alg1Info I ω t = some e →
      alg1Q I ω k t ≤ k * (k - 1) →
      (e.IsProposal → LikesApp I ω (alg1Trace I ω (t - 1)).Z e.app e.pos) ∧
      (e.IsProposal → ((k : ℤ) ^ 3 - (alg1Q I ω k t : ℤ) ≤
        ((Finset.univ.filter fun j : Fin m => ¬ ∃ i, partner (alg1Trace I ω (t - 1)).μ j = some i ∧
          LikesPos I ω (alg1Trace I ω (t - 1)).Z j i).card : ℤ))) := by sorry

end InterviewSched
