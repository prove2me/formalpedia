-- Prove2me | Theorems.hex_80.hex_b4.Thm_HotellingEq_theorem_3
-- name    : HotellingEq.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:07.402677+00:00
-- url     : https://prove2.me/theorems/80b4b52e-8927-5236-82dc-c4e0be4dff75
-- title:
--   Theorem 3 — an equilibrium with positions in bit(m)
-- statement:
--   In the Section 3 model (integral voter locations, m candidates at distinct points of [0, R]), if an equilibrium exists then there is one in which every position is a rational number in [0, R], and in fact lies in bit(m).
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - reading: bit(i) = {x = a/b ∈ Q+ ∩ [0, R] : b = 2^i} → bit R i = 2^{−i}ℤ ∩ [0, R] (fraction not reduced; 0 included); reason: the paper uses Pv ⊆ bit(0) and bit(t − 1) ⊆ bit(t) (PDF 27-28); Example 3.1 has a candidate at 0
-- source:
--   arXiv:2412.12523v2, Theorem 3, p. 8

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Theorem 3 (PDF p. 8): if an equilibrium exists, there is one in which every position is a rational number in `[0, R]`, and further lies in `bit(m)`. -/
theorem theorem_3 (I : IntInstance) (m : ℕ) (h : ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S) :
    ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S ∧
      ∀ s ∈ S, (∃ q : ℚ, s = (q : ℝ)) ∧ s ∈ bit I.R m := by sorry

end HotellingEq
