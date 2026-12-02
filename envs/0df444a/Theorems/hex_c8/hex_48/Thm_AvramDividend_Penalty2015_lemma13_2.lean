-- Prove2me | Theorems.hex_c8.hex_48.Thm_AvramDividend_Penalty2015_lemma13_2
-- name    : AvramDividend.Penalty2015.lemma13_2
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:26:34.922387+00:00
-- url     : https://prove2.me/theorems/c8483453-8bc4-59dc-bfd5-86a6d73a815b
-- title:
--   Lemma 13.2 (Optimal bands for exponential claims)
-- statement:
--   For Cramér–Lundberg surplus with exponential claims, the selected single band is globally optimal for exponential penalties with a finite exponential moment and for affine penalties. At zero cost the threshold inequalities determine whether the barrier is zero; otherwise it is the unique positive stationary point of the reflection gain. At positive cost the band maximises the two-variable gain.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Lemma 13.2.

import Definitions.hex_a0.hex_50.Def_AvramDividend_Penalty2015_RecursiveBands
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem lemma13_2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (p lam μ : ℝ) (hmodel : ExponentialClaims L p lam μ) :
    (∀ c v : ℝ, c < 0 → v < 0 → -μ < v →
      let w := fun x : ℝ => c * Real.exp (v * x)
      IsPenalty L.ν w →
      let F := gerberFunction L q W w
      ∃ l b : ℝ, IsLastBand K 0 W F l b ∧
        (∀ x ≥ 0, actualBandValue L q K w l b x = optimalValue L .through q K w x) ∧
        (K = 0 → ((q + lam)^2 - lam * μ * p ≥ -c * lam * q * μ^2 / (v + μ) →
          b = 0) ∧
          ((q + lam)^2 - lam * μ * p < -c * lam * q * μ^2 / (v + μ) →
            0 < b ∧ ∀ y > 0, reflectionStationary W F y = 0 ↔ y = b))) ∧
    (∀ c c₀ : ℝ, 0 ≤ c → c₀ ≤ 0 →
      let w := fun x : ℝ => c * x + c₀
      IsPenalty L.ν w →
      let F := gerberFunction L q W w
      ∃ l b : ℝ, IsLastBand K 0 W F l b ∧
        (∀ x ≥ 0, actualBandValue L q K w l b x = optimalValue L .through q K w x) ∧
        (K = 0 → ((q + lam)^2 - lam * μ * p ≥ lam * q * (c - c₀ * μ) →
          b = 0) ∧
          ((q + lam)^2 - lam * μ * p < lam * q * (c - c₀ * μ) →
            0 < b ∧ ∀ y > 0, reflectionStationary W F y = 0 ↔ y = b))) := by
  sorry

end AvramDividend.Penalty2015
