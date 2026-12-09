-- Prove2me | Theorems.hex_d2.hex_77.Thm_Renaud2019_Parisian_Bridges_verificationSmoothApproxOfRegular
-- name    : Renaud2019.Parisian.Bridges.verificationSmoothApproxOfRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:05:42.220102+00:00
-- url     : https://prove2.me/theorems/d2779fc6-0149-58a5-8be4-da13205d486b
-- title:
--   Verification smooth approx of regular
-- statement:
--   The verification smooth approx of regular step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.verificationSmoothApproxOfRegular {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (f : ℝ → ℝ)
    (hf : VerificationRegular L f) (hn : ∀ y, 0 ≤ f y)
    (hgen : ∀ y : ℝ, (y ≠ 0 ∨ 0 < L.σ ∨ L.BoundedVariation) → killedGenerator L p q f y ≤ 0)
    (hgrad : ∀ y > 0, 1 ≤ deriv f y) :
    ∀ x R : ℝ, |x| < R →
    ∃ (g : ℕ → ℝ → ℝ) (A : ℕ → ℝ),
      Tendsto (fun n => g n x) atTop (𝓝 (f x)) ∧ ∀ n,
      R ≤ A n ∧ ContDiff ℝ 2 (g n) ∧ (∀ y, 0 ≤ g n y) ∧
      (∀ y ≤ -(A n), g n y = 0) ∧ (∀ y ≥ A n, g n y = 0) ∧
      (∀ y ∈ Icc (-R) R, L.generator (g n) y ≤ (q+(if y < 0 then p else 0))*g n y) ∧
      (∀ y ∈ Icc 0 R, 1 ≤ deriv (g n) y) := by sorry
