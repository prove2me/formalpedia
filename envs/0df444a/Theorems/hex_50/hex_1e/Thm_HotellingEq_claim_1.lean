-- Prove2me | Theorems.hex_50.hex_1e.Thm_HotellingEq_claim_1
-- name    : HotellingEq.claim_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:34.255835+00:00
-- url     : https://prove2.me/theorems/501ef490-cfa2-52df-a241-03a5e77ed2e1
-- title:
--   Claim 1 (proof of Theorem 4) — Algorithm 3 returns an equilibrium in χ
-- statement:
--   On a Section 3 equilibrium with every position in bit(m), Algorithm 3 (χ-shifting) returns an equilibrium with every position in χ.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: "is a PNE" for the configuration of a run → IsSortedPNE: s1 < ⋯ < sm in [0, R] and the set {s1, …, sm} is a PNE; reason: a configuration of the algorithms is a profile of m distinct ordered points
--   - encoding: Algorithm 3 as printed → a3Run: steps i = 1, …, m in order; x = ⌊s_i⌋ + 1 (the least integer > s_i); the condition s_{i+1} ∈ (s_i, x − 2i/2^m] requires i < m; s_{i+1} is moved before s_i; reason: the printed algorithm; s_{m+1} = +∞
--   - reading: "Algorithm 3 returns an equilibrium" → hypothesis: the input is an equilibrium with every position in bit(m); reason: the stated input of Algorithm 3 (PDF 12-13: "we begin with such an equilibrium S … and use it as input")
-- source:
--   arXiv:2412.12523v2, Claim 1 (proof of Theorem 4), p. 13

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 1 (proof of Theorem 4, PDF p. 13): on an equilibrium with every position in `bit(m)`, Algorithm 3 returns an equilibrium with every position in `χ`. -/
theorem claim_1 (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0)
    (hbit : ∀ j ∈ Finset.Icc 1 m, s0 j ∈ bit I.R m) :
    IsSortedPNE I m (a3Run I.R m s0) ∧ ∀ j ∈ Finset.Icc 1 m, a3Run I.R m s0 j ∈ chi I.R m := by sorry

end HotellingEq
