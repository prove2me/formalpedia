-- Prove2me | Theorems.hex_9b.hex_69.Thm_Renaud2019_Parisian_Bridges_verificationFromSmoothSuperCandidateApprox
-- name    : Renaud2019.Parisian.Bridges.verificationFromSmoothSuperCandidateApprox
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:05:29.563152+00:00
-- url     : https://prove2.me/theorems/9b69d604-f2f1-5399-8932-dd2d0b857271
-- title:
--   Verification from smooth super candidate approx
-- statement:
--   The verification from smooth super candidate approx step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.verificationFromSmoothSuperCandidateApprox {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (f : ℝ → ℝ)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (hD : RealisesValue L p q f D)
    (hInt : ∀ (x : ℝ) (D' : ℝ≥0 → Ω → ℝ), IsParisianPolicy L x D' →
      ∀ t : ℝ≥0, Integrable (D' t) P)
    (hApprox : ∀ (x R : ℝ), |x| < R →
      ∃ (g : ℕ → ℝ → ℝ) (A : ℕ → ℝ),
        Tendsto (fun n => g n x) atTop (𝓝 (f x)) ∧ ∀ n,
        R ≤ A n ∧ ContDiff ℝ 2 (g n) ∧ (∀ y, 0 ≤ g n y) ∧
        (∀ y ≤ -(A n), g n y = 0) ∧ (∀ y ≥ A n, g n y = 0) ∧
        (∀ y ∈ Icc (-R) R, L.generator (g n) y ≤ (q+(if y < 0 then p else 0))*g n y) ∧
        (∀ y ∈ Icc 0 R, 1 ≤ deriv (g n) y)) :
    ∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x := by sorry
