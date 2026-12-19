-- Prove2me | Theorems.hex_6a.hex_cb.Thm_HotellingEq_proposition_6
-- name    : HotellingEq.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:09.884611+00:00
-- url     : https://prove2.me/theorems/6acbec3b-49fb-5503-857d-583edefff987
-- title:
--   Proposition 6 — O(n⁴m³) utility values with co-location
-- statement:
--   For finite Pc ⊆ ℤ₊ with n = |Pc| ≥ 1, m ≥ 1 and any voter measure, the set of utilities u(i, Ψ) over all profiles Ψ of m candidates on Pc is finite and has at most C·n⁴·m³ elements for a universal C.
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - encoding: O(·) → ∃ C universal (independent of the instance); reason: a bound uniform over instances
--   - encoding: |V| = O(n⁴m³) → V finite and ncard V ≤ C·n⁴·m³; reason: ncard of an infinite set would be 0, so finiteness is stated
-- source:
--   arXiv:2412.12523v2, Proposition 6, p. 32

import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Proposition 6 (PDF p. 32): the number of utility values is `O(n⁴m³)`, `n = |Pc|`. -/
theorem proposition_6 : ∃ C : ℝ, ∀ {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ),
    1 ≤ Pc.card → 1 ≤ m →
      (VsetMulti V.μ (↑(PcR Pc) : Set ℝ) m).Finite ∧
      ((VsetMulti V.μ (↑(PcR Pc) : Set ℝ) m).ncard : ℝ) ≤ C * (Pc.card : ℝ) ^ 4 * (m : ℝ) ^ 3 := by sorry

end HotellingEq
