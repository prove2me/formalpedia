-- Prove2me | Theorems.hex_6c.hex_db.Thm_HotellingEq_claim_18
-- name    : HotellingEq.claim_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:52.217623+00:00
-- url     : https://prove2.me/theorems/6cdbe39e-fe23-5c6d-88e0-285ea61f7fa6
-- title:
--   Claim 18 (proof of Theorem 9) — at most two locations per α-interval
-- statement:
--   In the Section 4 model with co-location allowed and ϵ ≤ 1/(4m), every ϵ-equilibrium Ψ has at most two distinct locations in any α-interval, and if an α-interval contains two the preceding and succeeding α-intervals contain none.
--
--   Differences from the source:
--   - encoding: voter density f : [0, R] → R+ ∪ {0}, f ≤ M, ∫_0^R f = 1; oracle F(z) = ∫_0^z f → DensityInstance (measurable f ≥ 0, f ≤ M on [0, R], ∫⁻ over [0, R] equal to 1); μ = f·Lebesgue on [0, R]; cdf z = μ[0, z]; reason: same instances
--   - reading: Appendix D.5: Section 4 model with co-location allowed → DensityInstance with D.1 profiles on Pc = [0, R], no δ-separation; reason: "remove this restriction in the appendix" (PDF 15)
--   - encoding: Ψ = (S, λ): sorted distinct locations with multiplicities λi > 0, Σλi = m; Ψ + s, Ψ − s → a finitely supported c : ℝ →₀ ℕ (support S, c(si) = λi); Ψ + s = c + single s 1, Ψ − s = c − single s 1; reason: exactly the two cases of each definition on PDF 31
--   - reading: "in the remainder, we will assume that ϵ ≤ 1/(4m)" (PDF 15) → hypotheses 0 < ϵ ≤ 1/(4m) and m ≥ 1; reason: standing assumption of the section in which the claim is stated
--   - reading: α-intervals (kα, (k+1)α] for k ∈ [R/α] → (kα, (k+1)α] for every k ∈ ℕ; the preceding interval is required empty only for k ≥ 1; reason: these intervals cover (0, R]; a candidate at 0 lies in none (k = 0 has no preceding α-interval in [0, R])
-- source:
--   arXiv:2412.12523v2, Claim 18 (proof of Theorem 9), p. 37

import Definitions.hex_33.hex_68.Def_HotellingEq_approxSec4
import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 18 (proof of Theorem 9, PDF p. 37): in any `ϵ`-equilibrium `Ψ` (co-location allowed, `ϵ ≤ 1/(4m)`) at most two distinct locations lie in any `α`-interval, and if two then the preceding and succeeding `α`-intervals are empty. -/
theorem claim_18 (I : DensityInstance) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hεm : ε ≤ 1 / (4 * (m : ℝ))) (c : ℝ →₀ ℕ) (hc : IsMProfile (Set.Icc 0 I.R) m c)
    (heq : IsMEpsEq I.μ (Set.Icc 0 I.R) ε c) :
    ∀ k : ℕ, ((↑c.support : Set ℝ) ∩ alphaInt (alphaOf I.M ε) k).ncard ≤ 2 ∧
      (((↑c.support : Set ℝ) ∩ alphaInt (alphaOf I.M ε) k).ncard = 2 →
        (1 ≤ k → (↑c.support : Set ℝ) ∩ alphaInt (alphaOf I.M ε) (k - 1) = ∅) ∧
        (↑c.support : Set ℝ) ∩ alphaInt (alphaOf I.M ε) (k + 1) = ∅) := by sorry

end HotellingEq
