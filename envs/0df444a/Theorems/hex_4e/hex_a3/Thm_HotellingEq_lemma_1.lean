-- Prove2me | Theorems.hex_4e.hex_a3.Thm_HotellingEq_lemma_1
-- name    : HotellingEq.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:33.035874+00:00
-- url     : https://prove2.me/theorems/4ea34e63-2dfb-5d50-b0e3-1839d11f60df
-- title:
--   Lemma 1 — shifting past no voter or reflection keeps all utilities
-- statement:
--   In a Section 3 equilibrium S, let A = B(s_{i−1}, Pv) ∪ Pv. If s_i ∉ A and x ∈ [0, R] satisfies s_i < x < s_{i+1} and A ∩ [s_i, x] = ∅, then moving candidate i to x leaves every candidate's utility unchanged.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - reading: "let x be a location" → x ∈ [0, R]; reason: locations of Section 3 are points of Pc = [0, R]; needed when s_{i+1} = +∞
-- source:
--   arXiv:2412.12523v2, Lemma 1, p. 10

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 1 (PDF p. 10): in a PNE, shifting candidate `i` right from `s_i ∉ A = B(s_{i−1}, Pv) ∪ Pv` to `x < s_{i+1}` without meeting `A` leaves every candidate's utility unchanged. -/
theorem lemma_1 (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) (s : ℝ) (hs : s ∈ S)
    (hsA : s ∉ reflBot I.Pv (leftNbr S s) ∪ I.PvR) (x : ℝ) (hx : x ∈ I.Pc) (hsx : s < x)
    (hxr : (x : WithTop ℝ) < rightNbr S s)
    (hA : Disjoint (reflBot I.Pv (leftNbr S s) ∪ I.PvR) (Set.Icc s x)) :
    ∀ t ∈ S, utilSet I.μ (moveTo S s x) (if t = s then x else t) = utilSet I.μ S t := by sorry

end HotellingEq
