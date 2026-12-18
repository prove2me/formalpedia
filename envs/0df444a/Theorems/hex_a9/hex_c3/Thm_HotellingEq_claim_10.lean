-- Prove2me | Theorems.hex_a9.hex_c3.Thm_HotellingEq_claim_10
-- name    : HotellingEq.claim_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:23.830108+00:00
-- url     : https://prove2.me/theorems/a9c35b17-6c36-568f-ad43-bebbd237ee80
-- title:
--   Claim 10 (proof of Lemma 8) — z ≠ Null yields x′ in bit(i − 1)
-- statement:
--   At an iteration of Algorithm 2 called in iteration i of Algorithm 1 (run on a Section 3 equilibrium) whose state has s_j ∈ (x − ϵ, x) and x ∈ bit(i − 1), if z ≠ Null there is x′ ∈ bit(i − 1) with s_{j+1} ∈ (x′ − ϵ, x′) or s_{j+2} ∈ (x′ − ϵ, x′).
--
--   Differences from the source:
--   - encoding: a statement inside a proof → the proof's context as explicit hypotheses; reason: the claim is only meaningful in that context
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: Algorithms 1 and 2 as printed, and "iteration t" / "iteration of Algorithm 2" → explicit state machines a1After / a1Pass / a2Trace / a2Step on s : ℕ → ℝ (candidate j at s j); iterations are indexed by the number of completed passes; reason: statements about runs of the algorithms need the algorithms as objects
--   - reading: ambiguities of Algorithms 1-2 (PDF 11-12) → min{y ∈ bit(i−1) | y > s} = nextBit (i−1) s; line 7 requires k < m; line 8 sets s_{k+1} then s_k; i increments after every pass; Null = empty max; B2 of an index > m is ∅; z in both sets takes line 10; s_0 = −∞ at line 5; at most m + 1 iterations of Algorithm 2; reason: the only readings under which the printed lines are defined; declared in the definition module
--   - reading: the context "Algorithm 2 is called at the ith iteration of Algorithm 1" on an equilibrium → hypothesis: the profile S_{i−1} at the call is a sorted PNE (IsSortedPNE); reason: this is the inductive hypothesis of Claim 7 under which the lemma is used (PDF 28-29)
--   - encoding: "is a PNE" for the configuration of a run → IsSortedPNE: s1 < ⋯ < sm in [0, R] and the set {s1, …, sm} is a PNE; reason: a configuration of the algorithms is a profile of m distinct ordered points
--   - reading: "If Z ≠ Null" → z ≠ Null, z the value of Algorithm 2 line 3; reason: capital Z is a typo; the proof of Lemma 8 writes both
-- source:
--   arXiv:2412.12523v2, Claim 10 (proof of Lemma 8), p. 27

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 10 (proof of Lemma 8, PDF p. 27): at an iteration of Algorithm 2 (called in iteration `i` of Algorithm 1) with `s_j ∈ (x − ϵ, x)` and `x ∈ bit(i − 1)`, if `z ≠ Null` there is `x′ ∈ bit(i − 1)` with `s_{j+1} ∈ (x′ − ϵ, x′)` or `s_{j+2} ∈ (x′ − ϵ, x′)`. -/
theorem claim_10 (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) (S : ℕ → ℝ)
    (hS : S = (a1After I.Pv I.R m s0 (i - 1)).s) (hnh : (a1After I.Pv I.R m s0 (i - 1)).halted = false)
    (hSP : IsSortedPNE I m S) (k : ℕ) (hk : firstOutside I.R (i - 1) m S = some k)
    (hb1 : ¬ (k + 1 ≤ m ∧ S (k + 1) ≤ nextBit (i - 1) (S k) - epsOf i))
    (hb2 : nextBit (i - 1) (S k) - epsOf i < S k) (n : ℕ)
    (hnd : (a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).done = false)
    (hj : (a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).s (a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).j ∈ Set.Ioo ((a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).x - epsOf i) (a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).x)
    (hx : (a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).x ∈ bit I.R (i - 1))
    (hz : a2Z I.Pv m (epsOf i) (a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n) ≠ ⊥) :
    ∃ x' ∈ bit I.R (i - 1),
      ((a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).j + 1 ≤ m ∧ (a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).s ((a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).j + 1) ∈ Set.Ioo (x' - epsOf i) x') ∨
        ((a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).j + 2 ≤ m ∧ (a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).s ((a2Trace I.Pv m i (epsOf i) (a2Init S k (nextBit (i - 1) (S k))) n).j + 2) ∈ Set.Ioo (x' - epsOf i) x') := by sorry

end HotellingEq
