-- Prove2me | Theorems.hex_7a.hex_47.Thm_HotellingEq_theorem_8
-- name    : HotellingEq.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:28.07009+00:00
-- url     : https://prove2.me/theorems/7a47d73d-5307-5a9d-b65e-1a1cb251c8e5
-- title:
--   Theorem 8 — with co-location, an equilibrium with locations in χ
-- statement:
--   In the Section 3 model with several candidates per location allowed (Appendix D.3), if an equilibrium Ψ of m candidates exists then there is one with every location in χ.
--
--   Differences from the source:
--   - reading: Appendix D.3 setting: Pv ⊆ {0, 1, …, R}, Pc = [0, R] → IntInstance (R ≥ 1, Pv ⊆ {0, …, R} nonempty, F ≥ 1 on Pv) and Pc = Icc 0 R; no δ; reason: as stated on PDF 34; Appendix D removes the separation
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
-- source:
--   arXiv:2412.12523v2, Theorem 8, p. 37

import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti
import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Theorem 8 (PDF p. 37): with several candidates per location allowed, if an equilibrium exists there is one with every location in `χ`. -/
theorem theorem_8 (I : IntInstance) (m : ℕ)
    (h : ∃ c : ℝ →₀ ℕ, IsMProfile I.Pc m c ∧ IsMPNE I.μ I.Pc c) :
    ∃ c : ℝ →₀ ℕ, IsMProfile I.Pc m c ∧ IsMPNE I.μ I.Pc c ∧ ∀ x ∈ c.support, x ∈ chi I.R m := by sorry

end HotellingEq
