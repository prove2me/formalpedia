-- Prove2me | Theorems.hex_97.hex_37.Thm_Renaud2019_Parisian_Bridges_verificationCutoffProfile
-- name    : Renaud2019.Parisian.Bridges.verificationCutoffProfile
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:53:25.589922+00:00
-- url     : https://prove2.me/theorems/9737ceef-88cd-5cec-b668-5e7cd544f86f
-- title:
--   Smooth cutoff retains the candidate on the enlarged reserve band
-- statement:
--   Choose a nonnegative smooth compact cutoff equal to one where the verification budget is applied.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_ea.hex_4e.Thm_Renaud2019_Parisian_Bridges_contDiffOneFromOneSidedFit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.verificationCutoffProfile {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ) (hf : VerificationRegular L f) (hn : ∀ y, 0 ≤ f y)
    (R : ℝ) (hR : 0 < R) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ f y) ∧
      (∀ y ≤ -(R+3), g y = 0) ∧ (∀ y ≥ R+3, g y = 0) ∧
      (∀ y ∈ Ioo (-(R+2)) (R+2), g =ᶠ[𝓝 y] f) ∧
      ContDiffOn ℝ 1 g (Ici 0) ∧ ContDiffOn ℝ 2 g (Iic 0) ∧
      (¬ L.BoundedVariation → ContDiff ℝ 1 g ∧ ContDiffOn ℝ 2 g (Ioi 0)) ∧
      (0 < L.σ → ContDiffOn ℝ 2 g (Ici 0)) := by sorry
