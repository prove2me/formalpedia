-- Prove2me | Theorems.hex_d4.hex_d0.Thm_InterviewSched_corollary_27_2
-- name    : InterviewSched.corollary_27_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:00.872035+00:00
-- url     : https://prove2.me/theorems/d4d0baa3-c8e9-5c9b-bbb2-e6d345a0e88f
-- title:
--   Corollary 27.2 — Non-k-bad, t ≥ t0 with Q(t) ≤ k(k − 1): every proposal in [t0, t] is by an applicant who interviewed in some earlier iteration t′ ≥ t0; hence…
-- statement:
--   Corollary 27.2 (arXiv:2602.20358v2, p. 28). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`, realization not k-bad. For every `t ≥ t₀` with `Q(t) ≤ k(k − 1)`: (a) every proposal in an iteration `s ∈ [t₀, t]` is preceded by an interview of the proposing applicant in some iteration `s' ∈ [t₀, s)`; (b) hence an applicant acts (interviews or proposes) in some iteration of `[t₀, t]` iff she interviews in some iteration of `[t₀, t]`.
--
--   Differences from the source:
--   - reading: the after-t₀ analysis "assume[s] that n + k − 1 > m" (Remark, p. 25) and m ≥ n (Section A.3) → hypotheses n ≤ m, m + 1 < n + k and 1 ≤ k; reason: standing assumptions of Section A.3.3 copied into the statement, not new premises; k ∈ ℕ with the paper's k ≥ 1
--   - reading: "before time t₀" / "until iteration t₀" / "from t₀ onward" → BeforeT0: iterations t < t₀ (every iteration if t₀ is undefined); FromT0: iterations t ≥ t₀; reason: Definition 3.3 (t₀ undefined when never reached) and the split Y = Y₁ + Y₂ in the proof of Lemma 36
--   - reading: "(implying that an applicant is unmatched between t₀ and t if and only if she interviews between t₀ and t)" → for every applicant: she acts (interviews or proposes) in some iteration of [t₀, t] iff she interviews in some iteration of [t₀, t]; reason: read with "unmatched" as taking part in the process; the literal state reading fails for applicants that are unmatched at t₀ but not yet selected by iteration t (Corollary 25.1)
-- source:
--   arXiv:2602.20358v2, Corollary 27.2, p. 28 (PDF 28)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 27.2 (p. 28). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`, realization not
k-bad. For every `t ≥ t₀` with `Q(t) ≤ k(k − 1)`: (a) every proposal in an iteration `s ∈ [t₀, t]`
is preceded by an interview of the proposing applicant in some iteration `s' ∈ [t₀, s)`; (b) hence
an applicant acts (interviews or proposes) in some iteration of `[t₀, t]` iff she interviews in some
iteration of `[t₀, t]`. -/
theorem corollary_27_2 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hmk : m + 1 < n + k) (ω : ValueTable n m) (hgood : ¬ Alg1KBad I ω k) :
    ∀ t, FromT0 (alg1T0 I ω k) t → alg1Q I ω k t ≤ k * (k - 1) →
      (∀ s (e : StepInfo n m), FromT0 (alg1T0 I ω k) s → s ≤ t → alg1Info I ω s = some e →
        e.IsProposal → ∃ s' j', FromT0 (alg1T0 I ω k) s' ∧ s' < s ∧ Alg1InterviewAt I ω s' e.app j') ∧
      (∀ i : Fin n,
        (∃ (s : ℕ) (e : StepInfo n m), FromT0 (alg1T0 I ω k) s ∧ s ≤ t ∧ alg1Info I ω s = some e ∧
          e.app = i ∧ (e.act = Act.interview ∨ e.IsProposal)) ↔
        (∃ s j, FromT0 (alg1T0 I ω k) s ∧ s ≤ t ∧ Alg1InterviewAt I ω s i j)) := by sorry

end InterviewSched
