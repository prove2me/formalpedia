-- Prove2me | Theorems.hex_99.hex_13.Thm_HotellingEq_proposition_3
-- name    : HotellingEq.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:05.244955+00:00
-- url     : https://prove2.me/theorems/9913350f-4972-5044-b287-614b8085f6ca
-- title:
--   Proposition 3 — reflections preserve χᵢ inside [0, R]
-- statement:
--   For i ∈ {0, …, m}, z ∈ χᵢ and p ∈ Pv, the reflection fr(z, p) is either outside [0, R] or in χᵢ.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
-- source:
--   arXiv:2412.12523v2, Proposition 3, p. 12

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Proposition 3 (PDF p. 12): for `z ∈ χᵢ`, `i ∈ {0, …, m}`, and `p ∈ Pv`, the reflection `fr(z, p)` is outside `[0, R]` or in `χᵢ`. -/
theorem proposition_3 (I : IntInstance) (m i : ℕ) (hi : i ≤ m) (z : ℝ) (hz : z ∈ chiSet I.R m i)
    (p : ℕ) (hp : p ∈ I.Pv) :
    fr z (p : ℝ) ∉ Set.Icc (0 : ℝ) I.R ∨ fr z (p : ℝ) ∈ chiSet I.R m i := by sorry

end HotellingEq
