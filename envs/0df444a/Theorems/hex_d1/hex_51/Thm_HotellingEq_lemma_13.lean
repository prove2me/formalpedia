-- Prove2me | Theorems.hex_d1.hex_51.Thm_HotellingEq_lemma_13
-- name    : HotellingEq.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:23.705389+00:00
-- url     : https://prove2.me/theorems/d1516c11-16ea-5b2e-8370-5ade621b66c7
-- title:
--   Lemma 13 — shifting a location past no barrier keeps utilities
-- statement:
--   In an equilibrium Ψ (Appendix D.3), if s_i ∉ A = B(s_{i−1}, Pv) ∪ Pv and x ∈ [0, R] with s_i < x < s_{i+1} and A ∩ [s_i, x] = ∅, then moving all candidates at s_i to x leaves every utility unchanged.
--
--   Differences from the source:
--   - reading: Appendix D.3 setting: Pv ⊆ {0, 1, …, R}, Pc = [0, R] → IntInstance (R ≥ 1, Pv ⊆ {0, …, R} nonempty, F ≥ 1 on Pv) and Pc = Icc 0 R; no δ; reason: as stated on PDF 34; Appendix D removes the separation
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - reading: "let x be a location" → x ∈ [0, R]; reason: locations of Section 3 are points of Pc = [0, R]; needed when s_{i+1} = +∞
-- source:
--   arXiv:2412.12523v2, Lemma 13, p. 35

import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti
import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 13 (PDF p. 35): in an equilibrium `Ψ`, moving all candidates at `s_i ∉ A = B(s_{i−1}, Pv) ∪ Pv` to `x ∈ (s_i, s_{i+1})` with `A ∩ [s_i, x] = ∅` leaves every utility unchanged. -/
theorem lemma_13 (I : IntInstance) (c : ℝ →₀ ℕ) (hc : (↑c.support : Set ℝ) ⊆ I.Pc)
    (hP : IsMPNE I.μ I.Pc c) (s : ℝ) (hs : s ∈ c.support)
    (hsA : s ∉ reflBot I.Pv (leftNbr c.support s) ∪ I.PvR) (x : ℝ) (hx : x ∈ I.Pc) (hsx : s < x)
    (hxr : (x : WithTop ℝ) < rightNbr c.support s)
    (hA : Disjoint (reflBot I.Pv (leftNbr c.support s) ∪ I.PvR) (Set.Icc s x)) :
    ∀ t ∈ c.support,
      utilMulti I.μ (shiftLoc c s x) (if t = s then x else t) = utilMulti I.μ c t := by sorry

end HotellingEq
