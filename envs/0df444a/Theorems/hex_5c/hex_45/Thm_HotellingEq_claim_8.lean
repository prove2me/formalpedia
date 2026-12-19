-- Prove2me | Theorems.hex_5c.hex_45.Thm_HotellingEq_claim_8
-- name    : HotellingEq.claim_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:31.680788+00:00
-- url     : https://prove2.me/theorems/5c45cbbf-1e8c-5cf0-8fe9-ae877a40a2a6
-- title:
--   Claim 8 (proof of Lemma 7) — adjacent candidates share no votes
-- statement:
--   In a Section 3 equilibrium no two adjacent candidates share votes: no voter location is the midpoint of two adjacent candidates.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - reading: "no two candidates share votes" → no p ∈ Pv equals µ(s, t) for adjacent candidates s < t; reason: votes are split only at a midpoint atom between neighbours (PDF 5); the proof treats exactly this case
-- source:
--   arXiv:2412.12523v2, Claim 8 (proof of Lemma 7), p. 27

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 8 (proof of Lemma 7, PDF p. 27): in a PNE no two adjacent candidates share votes: no voter location is the midpoint of two adjacent candidates. -/
theorem claim_8 (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) :
    ∀ s ∈ S, ∀ t ∈ S, rightNbr S s = (t : WithTop ℝ) → ∀ p ∈ I.Pv, (p : ℝ) ≠ mid s t := by sorry

end HotellingEq
