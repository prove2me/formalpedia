-- Prove2me | Theorems.hex_66.hex_4e.Thm_HotellingEq_claim_19
-- name    : HotellingEq.claim_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:04.608482+00:00
-- url     : https://prove2.me/theorems/664e77d8-51e0-5e43-b4db-6cb34ee99285
-- title:
--   Claim 19 (proof of Theorem 9) — rounding locations gives a 2ϵ-equilibrium
-- statement:
--   In the Section 4 model with co-location allowed, ϵ ≤ 1/(4m), and 1/α, R/α integers, rounding the locations of an ϵ-equilibrium (S, λ) to α-positions as in Section 4, with the multiplicities unchanged, gives a profile (S′, λ) on Pα that is a 2ϵ-equilibrium.
--
--   Differences from the source:
--   - encoding: voter density f : [0, R] → R+ ∪ {0}, f ≤ M, ∫_0^R f = 1; oracle F(z) = ∫_0^z f → DensityInstance (measurable f ≥ 0, f ≤ M on [0, R], ∫⁻ over [0, R] equal to 1); μ = f·Lebesgue on [0, R]; cdf z = μ[0, z]; reason: same instances
--   - reading: Appendix D.5: Section 4 model with co-location allowed → DensityInstance with D.1 profiles on Pc = [0, R], no δ-separation; reason: "remove this restriction in the appendix" (PDF 15)
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - reading: "in the remainder, we will assume that ϵ ≤ 1/(4m)" (PDF 15) → hypotheses 0 < ϵ ≤ 1/(4m) and m ≥ 1; reason: standing assumption of the section in which the claim is stated
--   - encoding: (S′, λ): the rounded locations with the same multiplicities → c.mapDomain (rounding) together with the statement that each rounded location carries the multiplicity of its original; reason: "the multiplicity vector λ stays same" (PDF 37): no two locations merge
--   - reading: "Claim D.5" (PDF 38) → this claim; reason: the text refers to Claim 19 under that name
--   - reading: 1/α an integer, Pα = {0, α, …, R} → hypotheses 1/α ∈ ℕ and R/α ∈ ℕ; reason: as in Section 4 (PDF 15)
-- source:
--   arXiv:2412.12523v2, Claim 19 (proof of Theorem 9), p. 37

import Definitions.hex_33.hex_68.Def_HotellingEq_approxSec4
import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 19 (proof of Theorem 9, PDF p. 37): rounding the locations of an `ϵ`-equilibrium to `α`-positions (multiplicities kept) gives a `2ϵ`-equilibrium. -/
theorem claim_19 (I : DensityInstance) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hεm : ε ≤ 1 / (4 * (m : ℝ))) (hα : ∃ N : ℕ, 1 / alphaOf I.M ε = (N : ℝ))
    (hRα : ∃ N : ℕ, I.R / alphaOf I.M ε = (N : ℝ)) (c : ℝ →₀ ℕ)
    (hc : IsMProfile (Set.Icc 0 I.R) m c) (heq : IsMEpsEq I.μ (Set.Icc 0 I.R) ε c) :
    (↑(c.mapDomain (roundPt (alphaOf I.M ε) c.support)).support : Set ℝ) ⊆
        alphaGrid I.R (alphaOf I.M ε) ∧
      (∀ x ∈ c.support, (c.mapDomain (roundPt (alphaOf I.M ε) c.support))
        (roundPt (alphaOf I.M ε) c.support x) = c x) ∧
      IsMProfile (Set.Icc 0 I.R) m (c.mapDomain (roundPt (alphaOf I.M ε) c.support)) ∧
      IsMEpsEq I.μ (Set.Icc 0 I.R) (2 * ε) (c.mapDomain (roundPt (alphaOf I.M ε) c.support)) := by sorry

end HotellingEq
