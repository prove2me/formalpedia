-- Prove2me | Theorems.hex_53.hex_bf.Thm_HotellingEq_lemma_14
-- name    : HotellingEq.lemma_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:14.530773+00:00
-- url     : https://prove2.me/theorems/53bfd8ca-c73d-5b17-afa5-f6be4010da55
-- title:
--   Lemma 14 — barrier-free shifts of a location preserve equilibrium
-- statement:
--   In an equilibrium Ψ (Appendix D.3): moving all candidates at s_i right to x ∈ (s_i, s_{i+1}) ∩ [0, R] with s_i ∉ A and A ∩ [s_i, x] = ∅, A = B(s_{i−1}) ∪ B₂(s_{i−1}) ∪ B₂(s_{i−2}) ∪ Pv, gives an equilibrium; and the mirror statement for left moves with A = B(s_{i+1}) ∪ B₂(s_{i+1}) ∪ B₂(s_{i+2}) ∪ Pv.
--
--   Differences from the source:
--   - reading: Appendix D.3 setting: Pv ⊆ {0, 1, …, R}, Pc = [0, R] → IntInstance (R ≥ 1, Pv ⊆ {0, …, R} nonempty, F ≥ 1 on Pv) and Pc = Icc 0 R; no δ; reason: as stated on PDF 34; Appendix D removes the separation
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - reading: "let x be a location" → x ∈ [0, R]; reason: locations of Section 3 are points of Pc = [0, R]; needed when s_{i+1} = +∞
-- source:
--   arXiv:2412.12523v2, Lemma 14, p. 36

import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti
import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 14 (PDF p. 36): the analogue of Lemma 2 for profiles with several candidates per location (right and left shifts of a whole location). -/
theorem lemma_14 (I : IntInstance) (c : ℝ →₀ ℕ) (hc : (↑c.support : Set ℝ) ⊆ I.Pc)
    (hP : IsMPNE I.μ I.Pc c) :
    (∀ s ∈ c.support, s ∉ barrierRight I.Pv c.support s → ∀ x ∈ I.Pc, s < x →
        (x : WithTop ℝ) < rightNbr c.support s →
        Disjoint (barrierRight I.Pv c.support s) (Set.Icc s x) →
        IsMPNE I.μ I.Pc (shiftLoc c s x)) ∧
      (∀ s ∈ c.support, s ∉ barrierLeft I.Pv c.support s → ∀ x ∈ I.Pc,
        leftNbr c.support s < (x : WithBot ℝ) → x < s →
        Disjoint (barrierLeft I.Pv c.support s) (Set.Icc x s) →
        IsMPNE I.μ I.Pc (shiftLoc c s x)) := by sorry

end HotellingEq
