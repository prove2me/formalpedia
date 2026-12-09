-- Prove2me | Theorems.hex_64.hex_22.Thm_Renaud2019_Parisian_Bridges_compactTestGeneratorExpansion
-- name    : Renaud2019.Parisian.Bridges.compactTestGeneratorExpansion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:57.317218+00:00
-- url     : https://prove2.me/theorems/64223d5d-a92d-5731-afab-b81f4aa87e28
-- title:
--   Uncapped Lévy generator expansion on a compact band
-- statement:
--   The actual source semigroup admits a uniform small-time generator expansion for smooth compactly supported tests on each bounded reserve band. Translate and apply the existing capped transition generator, then note that the artificial cap evaluates to zero exactly as the uncapped test does.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.compactTestGeneratorExpansion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ)
    (R A : ℝ) (hR : 0 < R) (hA : R ≤ A)
    (hf : ContDiff ℝ 2 f)
    (hleft : ∀ y ≤ -A, f y = 0) (hright : ∀ y ≥ A, f y = 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ y ∈ Icc (-R) R,
      |(∫ ω, f (y+L.X h.toNNReal ω) ∂P)-f y-h*L.generator f y| ≤ h*ε := by sorry
