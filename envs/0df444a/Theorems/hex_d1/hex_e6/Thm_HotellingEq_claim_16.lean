-- Prove2me | Theorems.hex_d1.hex_e6.Thm_HotellingEq_claim_16
-- name    : HotellingEq.claim_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:37.98851+00:00
-- url     : https://prove2.me/theorems/d1e65f9d-8f1c-5751-a40f-e808bdd182d1
-- title:
--   Claim 16 (proof of Claim 7) — moving s_k to x − ϵ keeps equilibrium
-- statement:
--   If S_t is an equilibrium and at iteration t + 1 of Algorithm 1 we have s_{k+1} > x − ϵ ≥ s_k (s_{k+1} = +∞ allowed), then S_t with s_k moved to x − ϵ is an equilibrium.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: Algorithms 1 and 2 as printed, and "iteration t" / "iteration of Algorithm 2" → explicit state machines a1After / a1Pass / a2Trace / a2Step on s : ℕ → ℝ (candidate j at s j); iterations are indexed by the number of completed passes; reason: statements about runs of the algorithms need the algorithms as objects
--   - reading: ambiguities of Algorithms 1-2 (PDF 11-12) → min{y ∈ bit(i−1) | y > s} = nextBit (i−1) s; line 7 requires k < m; line 8 sets s_{k+1} then s_k; i increments after every pass; Null = empty max; B2 of an index > m is ∅; z in both sets takes line 10; s_0 = −∞ at line 5; at most m + 1 iterations of Algorithm 2; reason: the only readings under which the printed lines are defined; declared in the definition module
--   - encoding: "is a PNE" for the configuration of a run → IsSortedPNE: s1 < ⋯ < sm in [0, R] and the set {s1, …, sm} is a PNE; reason: a configuration of the algorithms is a profile of m distinct ordered points
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
-- source:
--   arXiv:2412.12523v2, Claim 16 (proof of Claim 7), p. 28

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 16 (proof of Claim 7, PDF p. 28): if `S_t` is a PNE and at iteration `t + 1` `s_{k+1} > x − ϵ ≥ s_k`, then `S_t` with `s_k` moved to `x − ϵ` is a PNE. -/
theorem claim_16 (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) (t : ℕ) (htm : t + 1 ≤ m) (S : ℕ → ℝ) (hS : S = (a1After I.Pv I.R m s0 t).s)
    (hnh : (a1After I.Pv I.R m s0 t).halted = false) (hSP : IsSortedPNE I m S) (k : ℕ)
    (hk : firstOutside I.R t m S = some k)
    (hlo : S k ≤ nextBit t (S k) - epsOf (t + 1))
    (hhi : (((nextBit t (S k) - epsOf (t + 1) : ℝ)) : WithTop ℝ) < sTop m S (k + 1)) :
    IsSortedPNE I m (Function.update S k (nextBit t (S k) - epsOf (t + 1))) := by sorry

end HotellingEq
