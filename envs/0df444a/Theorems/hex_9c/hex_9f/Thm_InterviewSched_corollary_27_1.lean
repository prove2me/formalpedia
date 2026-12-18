-- Prove2me | Theorems.hex_9c.hex_9f.Thm_InterviewSched_corollary_27_1
-- name    : InterviewSched.corollary_27_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:08.686304+00:00
-- url     : https://prove2.me/theorems/9c9f43d1-3d4c-5f48-9ab4-fcaaf48b64d3
-- title:
--   Corollary 27.1 — Non-k-bad, up to any t ≥ t0 with Q(t) ≤ k(k − 1): no mutually-liking tentative match (formed at any time) is broken by iteration t.
-- statement:
--   Corollary 27.1 (arXiv:2602.20358v2, p. 28). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`, realization not k-bad. For every `t ≥ t₀` with `Q(t) ≤ k(k − 1)`, no applicant and position that interim like each other and are tentatively matched (also before `t₀`) have their match broken by iteration `t`.
--
--   Differences from the source:
--   - reading: the after-t₀ analysis "assume[s] that n + k − 1 > m" (Remark, p. 25) and m ≥ n (Section A.3) → hypotheses n ≤ m, m + 1 < n + k and 1 ≤ k; reason: standing assumptions of Section A.3.3 copied into the statement, not new premises; k ∈ ℕ with the paper's k ≥ 1
--   - reading: "before time t₀" / "until iteration t₀" / "from t₀ onward" → BeforeT0: iterations t < t₀ (every iteration if t₀ is undefined); FromT0: iterations t ≥ t₀; reason: Definition 3.3 (t₀ undefined when never reached) and the split Y = Y₁ + Y₂ in the proof of Lemma 36
--   - reading: "their match is later broken" → broken in some state s′ with s < s′ ≤ t; reason: the statement is for the iterations up to t
-- source:
--   arXiv:2602.20358v2, Corollary 27.1, p. 28 (PDF 28)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 27.1 (p. 28). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`, realization not
k-bad. For every `t ≥ t₀` with `Q(t) ≤ k(k − 1)`, no applicant and position that interim like each
other and are tentatively matched (also before `t₀`) have their match broken by iteration `t`. -/
theorem corollary_27_1 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hmk : m + 1 < n + k) (ω : ValueTable n m) (hgood : ¬ Alg1KBad I ω k) :
    ∀ t, FromT0 (alg1T0 I ω k) t → alg1Q I ω k t ≤ k * (k - 1) →
      ¬ ∃ (i : Fin n) (j : Fin m) (s s' : ℕ), s < s' ∧ s' ≤ t ∧
        LikeEachOther I ω (alg1Trace I ω s).Z i j ∧ (alg1Trace I ω s).μ i = some j ∧
        (alg1Trace I ω s').μ i ≠ some j := by sorry

end InterviewSched
