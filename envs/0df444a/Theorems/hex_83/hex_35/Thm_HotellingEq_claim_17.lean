-- Prove2me | Theorems.hex_83.hex_35.Thm_HotellingEq_claim_17
-- name    : HotellingEq.claim_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:55.013543+00:00
-- url     : https://prove2.me/theorems/83350b54-fa12-5e4f-9f5d-7bece8cb609f
-- title:
--   Claim 17 (proof of Theorem 8) — location-level Algorithm 1
-- statement:
--   Run Algorithm 1 on the locations (|S|, S, Pv) of an equilibrium Ψ = (S, λ) (Appendix D.3), moving co-located candidates together. After i ≤ |S| iterations at least i locations are in bit(i) and the configuration (with the same multiplicities) is an equilibrium.
--
--   Differences from the source:
--   - reading: Appendix D.3 setting: Pv ⊆ {0, 1, …, R}, Pc = [0, R] → IntInstance (R ≥ 1, Pv ⊆ {0, …, R} nonempty, F ≥ 1 on Pv) and Pc = Icc 0 R; no δ; reason: as stated on PDF 34; Appendix D removes the separation
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - encoding: Algorithms 1 and 2 as printed, and "iteration t" / "iteration of Algorithm 2" → explicit state machines a1After / a1Pass / a2Trace / a2Step on s : ℕ → ℝ (candidate j at s j); iterations are indexed by the number of completed passes; reason: statements about runs of the algorithms need the algorithms as objects
--   - reading: ambiguities of Algorithms 1-2 (PDF 11-12) → min{y ∈ bit(i−1) | y > s} = nextBit (i−1) s; line 7 requires k < m; line 8 sets s_{k+1} then s_k; i increments after every pass; Null = empty max; B2 of an index > m is ∅; z in both sets takes line 10; s_0 = −∞ at line 5; at most m + 1 iterations of Algorithm 2; reason: the only readings under which the printed lines are defined; declared in the definition module
--   - reading: "at least i candidates are on locations in bit(i)" → at least i of the |S| locations are in bit(i); reason: D.3 interprets s_i as the ith location (PDF 36); i locations carry at least i candidates
--   - encoding: "the resulting configuration is a PNE" → the locations stay sorted in [0, R] and the profile with the same multiplicities is a D.1 equilibrium; reason: a configuration is a profile of ordered distinct locations
-- source:
--   arXiv:2412.12523v2, Claim 17 (proof of Theorem 8), p. 36

import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti
import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 17 (proof of Theorem 8, PDF p. 36): after `i` iterations of Algorithm 1 on the locations `(|S|, S, Pv)` (co-located candidates move together), at least `i` locations are in `bit(i)` and the configuration is a PNE. -/
theorem claim_17 (I : IntInstance) (k : ℕ) (s0 : ℕ → ℝ) (lam : ℕ → ℕ)
    (hs0 : IsSortedIn (I.R : ℝ) k s0) (hlam : ∀ j ∈ Finset.Icc 1 k, 1 ≤ lam j)
    (hP : IsMPNE I.μ I.Pc (ofLocs k s0 lam)) :
    ∀ i ≤ k, i ≤ {j : ℕ | j ∈ Finset.Icc 1 k ∧ (a1After I.Pv I.R k s0 i).s j ∈ bit I.R i}.ncard ∧
      IsSortedIn (I.R : ℝ) k (a1After I.Pv I.R k s0 i).s ∧
      IsMPNE I.μ I.Pc (ofLocs k (a1After I.Pv I.R k s0 i).s lam) := by sorry

end HotellingEq
