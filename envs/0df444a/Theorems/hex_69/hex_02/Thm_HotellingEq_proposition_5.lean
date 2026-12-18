-- Prove2me | Theorems.hex_69.hex_02.Thm_HotellingEq_proposition_5
-- name    : HotellingEq.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:04.790326+00:00
-- url     : https://prove2.me/theorems/6902a665-ce2d-536c-b0f4-f63aa4cffeb7
-- title:
--   Proposition 5 — characterization of equilibria with co-location
-- statement:
--   For finite Pc ⊆ ℤ₊ and any voter measure, a profile Ψ = (S, λ) on Pc is an equilibrium iff (i) no candidate at s_i gains by moving to any s′ ∈ Pc ∩ [s_{i−1}, s_{i+1}], and (ii) every candidate's utility is at least u_new(s′, Ψ) for every s′ ∈ Pc.
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - encoding: max over Pc ∩ [s_{i−1}, s_{i+1}] and over Pc → ∀-form bounds; reason: no value is assigned to an empty set; equivalent for finite Pc
-- source:
--   arXiv:2412.12523v2, Proposition 5, p. 31

import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Proposition 5 (PDF p. 31): `Ψ = (S, λ)` is an equilibrium iff (i) no candidate at `s_i` gains by a location in `Pc ∩ [s_{i−1}, s_{i+1}]` and (ii) the minimum utility is at least `u_new(s′, Ψ)` for every `s′ ∈ Pc`; `∀`-forms. -/
theorem proposition_5 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (c : ℝ →₀ ℕ)
    (hc : (↑c.support : Set ℝ) ⊆ (↑(PcR Pc) : Set ℝ)) :
    IsMPNE V.μ (↑(PcR Pc) : Set ℝ) c ↔
      ((∀ x ∈ c.support, ∀ s ∈ PcR Pc, leftNbr c.support x ≤ (s : WithBot ℝ) →
          (s : WithTop ℝ) ≤ rightNbr c.support x →
          unewM V.μ (remCand c x) s ≤ utilMulti V.μ c x) ∧
        (∀ x ∈ c.support, ∀ s ∈ PcR Pc, unewM V.μ c s ≤ utilMulti V.μ c x)) := by sorry

end HotellingEq
