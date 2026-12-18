-- Prove2me | Theorems.hex_60.hex_08.Thm_HotellingEq_claim_3
-- name    : HotellingEq.claim_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:15.89464+00:00
-- url     : https://prove2.me/theorems/6008d031-f797-5a8a-a22d-c9a6d7c84632
-- title:
--   Claim 3 (proof of Theorem 7) — the rounded profile is a 2ϵ-equilibrium on Pα
-- statement:
--   In the Section 4 model with ϵ ≤ 1/(4m), 1/α and R/α integers and all sufficiently small δ, rounding an ϵ-equilibrium S to α-positions (a lone candidate in (kα, (k+1)α] to (k+1)α; of two, the left to kα and the right to (k+1)α) gives a profile S′ ⊆ Pα of m δ-separated candidates that is a 2ϵ-equilibrium.
--
--   Differences from the source:
--   - encoding: voter density f : [0, R] → R+ ∪ {0}, f ≤ M, ∫_0^R f = 1; oracle F(z) = ∫_0^z f → DensityInstance (measurable f ≥ 0, f ≤ M on [0, R], ∫⁻ over [0, R] equal to 1); μ = f·Lebesgue on [0, R]; cdf z = μ[0, z]; reason: same instances
--   - reading: δ "approaching zero, smaller than any of the other parameters", Mδ < 10⁻³ (PDF 5, 15) → ∃ δ₀(m, M, R, ϵ) > 0 with M·δ₀ < 10⁻³ such that the claim holds for every δ ∈ (0, δ₀]; reason: the paper never fixes δ; "for all sufficiently small δ" is the reading of "approaching zero"
--   - reading: ϵ-equilibrium (PDF 5): deviations s′i ∈ [0, 1] → deviations s′ ∈ [0, R] with |s′ − sj| ≥ δ for j ≠ i; reason: typo: the candidate space of Section 4 is Pc = [0, R]
--   - reading: "in the remainder, we will assume that ϵ ≤ 1/(4m)" (PDF 15) → hypotheses 0 < ϵ ≤ 1/(4m) and m ≥ 1; reason: standing assumption of the section in which the claim is stated
--   - reading: α-intervals (kα, (k+1)α] for k ∈ [R/α] → (kα, (k+1)α] for every k ∈ ℕ; the preceding interval is required empty only for k ≥ 1; reason: these intervals cover (0, R]; a candidate at 0 lies in none (k = 0 has no preceding α-interval in [0, R])
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - reading: 1/α an integer, Pα = {0, α, …, R} → hypotheses 1/α ∈ ℕ and R/α ∈ ℕ; reason: the printed assumption (PDF 15); Pα ends at R only if R/α ∈ ℕ
--   - reading: the rounding of PDF 15 → roundPt: a candidate at 0 (in no α-interval) stays; reason: the printed rule covers candidates in (0, R]
-- source:
--   arXiv:2412.12523v2, Claim 3 (proof of Theorem 7), p. 15

import Definitions.hex_33.hex_68.Def_HotellingEq_approxSec4

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 3 (proof of Theorem 7, PDF p. 15): the rounded profile `S′` lies in `P_α` and is a `2ϵ`-equilibrium. -/
theorem claim_3 : ∃ δ₀ : ℕ → ℝ → ℝ → ℝ → ℝ, (∀ m M R ε, 0 < δ₀ m M R ε ∧ M * δ₀ m M R ε < 1 / 1000) ∧
    ∀ (I : DensityInstance) (m : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (4 * (m : ℝ)) →
    (∃ N : ℕ, 1 / alphaOf I.M ε = (N : ℝ)) → (∃ N : ℕ, I.R / alphaOf I.M ε = (N : ℝ)) →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ m I.M I.R ε →
    ∀ S : Finset ℝ, IsProfile (Set.Icc 0 I.R) m S → IsSeparated δ S →
      IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S →
      (↑(roundSec4 (alphaOf I.M ε) S) : Set ℝ) ⊆ alphaGrid I.R (alphaOf I.M ε) ∧
      IsProfile (Set.Icc 0 I.R) m (roundSec4 (alphaOf I.M ε) S) ∧
      IsSeparated δ (roundSec4 (alphaOf I.M ε) S) ∧
      IsEpsEq I.μ (Set.Icc 0 I.R) δ (2 * ε) (roundSec4 (alphaOf I.M ε) S) := by sorry

end HotellingEq
