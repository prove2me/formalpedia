-- Prove2me | Theorems.hex_b1.hex_75.Thm_actualScalarRenewalPotentialLaplaceFromTimeTestsV1
-- name    : actualScalarRenewalPotentialLaplaceFromTimeTestsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T17:08:57.578105+00:00
-- url     : https://prove2.me/theorems/b175c666-759c-5103-8580-6fb58d7fe1e0
-- title:
--   Laplace transform of the renewal measure of the actual ascending height
-- statement:
--   The potential of the actual clock has Laplace transform the reciprocal of its supplied scalar exponent. Project the bivariate potential to height, identify its transform, and use the one-time Laplace law to identify the exponent. The result includes infinite potential and does not assume positive killing.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.8: passage and ascending renewal comparison

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem actualScalarRenewalPotentialLaplaceFromTimeTestsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (φ : ℝ → ℝ)
    (hTime : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, let u := inverseLocalTime L t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*φ b))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) :
    ∀ b : ℝ, 0 ≤ b → (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂U) = (ENNReal.ofReal (φ b))⁻¹ := by sorry
