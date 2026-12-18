-- Prove2me | Theorems.hex_b6.hex_65.Thm_HotellingEq_lemma_12
-- name    : HotellingEq.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:00.077717+00:00
-- url     : https://prove2.me/theorems/b665db02-dbd1-5da5-9ff2-a63a12a79686
-- title:
--   Lemma 12 — at most two candidates at a voterless location
-- statement:
--   In an equilibrium Ψ (Appendix D.3: integral voters, Pc = [0, R]), if λ_i ≥ 2 candidates share a location s_i ∉ Pv then λ_i = 2 and u_L(i, Ψ) = u_R(i, Ψ).
--
--   Differences from the source:
--   - reading: Appendix D.3 setting: Pv ⊆ {0, 1, …, R}, Pc = [0, R] → IntInstance (R ≥ 1, Pv ⊆ {0, …, R} nonempty, F ≥ 1 on Pv) and Pc = Icc 0 R; no δ; reason: as stated on PDF 34; Appendix D removes the separation
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - encoding: F(µ(s_{i−1}, s_i), v_L(i)) with v_L(i) possibly undefined → the mass of [µ(s_{i−1}, s_i), v_L(i)], 0 if v_L(i) does not exist (or the interval is empty); symmetrically for u_R; reason: F(a, b) = 0 for a > b; no voter on that side means no votes from it
-- source:
--   arXiv:2412.12523v2, Lemma 12, p. 35

import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti
import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 12 (PDF p. 35): in an equilibrium, a location `s_i ∉ Pv` with `λ_i ≥ 2` has `λ_i = 2` and `u_L(i, Ψ) = u_R(i, Ψ)`. -/
theorem lemma_12 (I : IntInstance) (c : ℝ →₀ ℕ) (hc : (↑c.support : Set ℝ) ⊆ I.Pc)
    (hP : IsMPNE I.μ I.Pc c) (x : ℝ) (hx : x ∈ c.support) (h2 : 2 ≤ c x) (hxv : x ∉ I.PvR) :
    c x = 2 ∧ uL I.μ I.Pv c x = uR I.μ I.Pv c x := by sorry

end HotellingEq
