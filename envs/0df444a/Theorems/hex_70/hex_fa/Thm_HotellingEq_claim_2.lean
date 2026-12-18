-- Prove2me | Theorems.hex_70.hex_fa.Thm_HotellingEq_claim_2
-- name    : HotellingEq.claim_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:38.457828+00:00
-- url     : https://prove2.me/theorems/70faa5aa-44c0-55d6-b63a-08f54f8d882e
-- title:
--   Claim 2 (proof of Theorem 7) — at most two candidates per α-interval
-- statement:
--   In the Section 4 model with ϵ ≤ 1/(4m) and all sufficiently small δ, every ϵ-equilibrium has at most two candidates in any α-interval (α = ϵ/(4M)), and if an α-interval contains two candidates the preceding and the succeeding α-intervals contain none.
--
--   Differences from the source:
--   - encoding: voter density f : [0, R] → R+ ∪ {0}, f ≤ M, ∫_0^R f = 1; oracle F(z) = ∫_0^z f → DensityInstance (measurable f ≥ 0, f ≤ M on [0, R], ∫⁻ over [0, R] equal to 1); μ = f·Lebesgue on [0, R]; cdf z = μ[0, z]; reason: same instances
--   - reading: δ "approaching zero, smaller than any of the other parameters", Mδ < 10⁻³ (PDF 5, 15) → ∃ δ₀(m, M, R, ϵ) > 0 with M·δ₀ < 10⁻³ such that the claim holds for every δ ∈ (0, δ₀]; reason: the paper never fixes δ; "for all sufficiently small δ" is the reading of "approaching zero"
--   - reading: ϵ-equilibrium (PDF 5): deviations s′i ∈ [0, 1] → deviations s′ ∈ [0, R] with |s′ − sj| ≥ δ for j ≠ i; reason: typo: the candidate space of Section 4 is Pc = [0, R]
--   - reading: "in the remainder, we will assume that ϵ ≤ 1/(4m)" (PDF 15) → hypotheses 0 < ϵ ≤ 1/(4m) and m ≥ 1; reason: standing assumption of the section in which the claim is stated
--   - reading: α-intervals (kα, (k+1)α] for k ∈ [R/α] → (kα, (k+1)α] for every k ∈ ℕ; the preceding interval is required empty only for k ≥ 1; reason: these intervals cover (0, R]; a candidate at 0 lies in none (k = 0 has no preceding α-interval in [0, R])
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
-- source:
--   arXiv:2412.12523v2, Claim 2 (proof of Theorem 7), p. 15

import Definitions.hex_33.hex_68.Def_HotellingEq_approxSec4

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 2 (proof of Theorem 7, PDF p. 15): in an `ϵ`-equilibrium (`ϵ ≤ 1/(4m)`, all sufficiently small `δ`) there are at most two candidates in any `α`-interval, and if two then the preceding and succeeding `α`-intervals are empty. -/
theorem claim_2 : ∃ δ₀ : ℕ → ℝ → ℝ → ℝ → ℝ, (∀ m M R ε, 0 < δ₀ m M R ε ∧ M * δ₀ m M R ε < 1 / 1000) ∧
    ∀ (I : DensityInstance) (m : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (4 * (m : ℝ)) →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ m I.M I.R ε →
    ∀ S : Finset ℝ, IsProfile (Set.Icc 0 I.R) m S → IsSeparated δ S →
      IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S →
    ∀ k : ℕ, ((↑S : Set ℝ) ∩ alphaInt (alphaOf I.M ε) k).ncard ≤ 2 ∧
      (((↑S : Set ℝ) ∩ alphaInt (alphaOf I.M ε) k).ncard = 2 →
        (1 ≤ k → (↑S : Set ℝ) ∩ alphaInt (alphaOf I.M ε) (k - 1) = ∅) ∧
        (↑S : Set ℝ) ∩ alphaInt (alphaOf I.M ε) (k + 1) = ∅) := by sorry

end HotellingEq
