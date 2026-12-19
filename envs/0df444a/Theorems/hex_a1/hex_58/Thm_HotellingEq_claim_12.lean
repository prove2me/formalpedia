-- Prove2me | Theorems.hex_a1.hex_58.Thm_HotellingEq_claim_12
-- name    : HotellingEq.claim_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:50.28649+00:00
-- url     : https://prove2.me/theorems/a1588a31-29ae-5cf2-bdf1-c0f4f0a0c877
-- title:
--   Claim 12 (proof of Claim 7) (corrected: barrier points intersected with [0, R])
-- statement:
--   If at iteration t of the while loop of Algorithm 1 (run on a Section 3 equilibrium) k ≠ Null, then the points of B(s_{k−1}, Pv) ∪ B₂(s_{k−1}, Pv) ∪ B₂(s_{k−2}, Pv) ∪ Pv that lie in [0, R] are in bit(t − 1).
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: Algorithms 1 and 2 as printed, and "iteration t" / "iteration of Algorithm 2" → explicit state machines a1After / a1Pass / a2Trace / a2Step on s : ℕ → ℝ (candidate j at s j); iterations are indexed by the number of completed passes; reason: statements about runs of the algorithms need the algorithms as objects
--   - reading: ambiguities of Algorithms 1-2 (PDF 11-12) → min{y ∈ bit(i−1) | y > s} = nextBit (i−1) s; line 7 requires k < m; line 8 sets s_{k+1} then s_k; i increments after every pass; Null = empty max; B2 of an index > m is ∅; z in both sets takes line 10; s_0 = −∞ at line 5; at most m + 1 iterations of Algorithm 2; reason: the only readings under which the printed lines are defined; declared in the definition module
--   - encoding: "is a PNE" for the configuration of a run → IsSortedPNE: s1 < ⋯ < sm in [0, R] and the set {s1, …, sm} is a PNE; reason: a configuration of the algorithms is a profile of m distinct ordered points
--   - correction: B(s_{k−1}, Pv) ∪ B₂(s_{k−1}, Pv) ∪ B₂(s_{k−2}, Pv) ∪ Pv ⊆ bit(t − 1) → (B(s_{k−1}) ∪ B₂(s_{k−1}) ∪ B₂(s_{k−2}) ∪ Pv) ∩ [0, R] ⊆ bit(t − 1); reason: bit(t − 1) ⊆ [0, R] by definition while reflections can leave [0, R]: for Pv = {0, 1, 2}, F = (1, 3, 2), R = 2, m = 2 and the PNE {1, 5/4}, iteration 1 has k = 2 and fr(s₁, 2) = 3 ∉ bit(0), so the printed inclusion fails (DISPROOF.md); every use (Claims 15, 16) intersects with [s_k, x) ⊆ [0, R]
-- source:
--   arXiv:2412.12523v2, Claim 12 (proof of Claim 7), p. 28

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 12 (proof of Claim 7, PDF p. 28), corrected: if at iteration `t` of Algorithm 1 `k ≠ Null`, then `(B(s_{k−1}, Pv) ∪ B₂(s_{k−1}, Pv) ∪ B₂(s_{k−2}, Pv) ∪ Pv) ∩ [0, R] ⊆ bit(t − 1)`. -/
theorem claim_12 (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (S : ℕ → ℝ) (hS : S = (a1After I.Pv I.R m s0 (t - 1)).s)
    (hnh : (a1After I.Pv I.R m s0 (t - 1)).halted = false)
    (k : ℕ) (hk : firstOutside I.R (t - 1) m S = some k) :
    (reflBot I.Pv (sBot S (k - 1)) ∪ refl2Bot I.Pv (sBot S (k - 1)) ∪ refl2Bot I.Pv (sBot S (k - 2)) ∪
        I.PvR) ∩ Set.Icc 0 (I.R : ℝ) ⊆ bit I.R (t - 1) := by sorry

end HotellingEq
