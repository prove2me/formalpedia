-- Prove2me | Theorems.hex_80.hex_3e.Thm_Noba2018_Periodic_Bridges_actualScalePrimitiveJumpDerivative
-- name    : Noba2018.Periodic.Bridges.actualScalePrimitiveJumpDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:54:03.876492+00:00
-- url     : https://prove2.me/theorems/803e3ee3-c5fc-5f16-a38d-b77064ce4cc8
-- title:
--   Derivative of the actual scale primitive jump integral
-- statement:
--   Obtain a uniform compact neighborhood bound and exclude the only zero-reserve crossing mark using absolute continuity.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Theorems.hex_f2.hex_97.Thm_Noba2018_Periodic_Bridges_primitiveJumpDifferentiateOfLocalLipschitz
import Theorems.hex_ec.hex_d9.Thm_Noba2018_Periodic_Bridges_primitiveJumpLipschitzBand
import Theorems.hex_ae.hex_18.Thm_Noba2018_Periodic_Bridges_scalePrimitiveLipschitzOnIic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.actualScalePrimitiveJumpDerivative {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hν : L.ν ≪ volume) (A : ℝ → ℝ)
    (hA0 : ∀ t < 0, A t = 0) (hAm : Monotone A) (hn : ∀ t, 0 ≤ A t)
    (hAC : ContinuousOn A (Ici 0)) (hA2 : ContDiffOn ℝ 2 A (Ioi 0))
    (hU0 : ∀ t < 0, Wbar A t = 0) (hU : Continuous (Wbar A))
    (hU2 : ContDiffOn ℝ 2 (Wbar A) (Ioi 0))
    (hUD : ∀ t ≠ 0, HasDerivAt (Wbar A) (A t) t) (x : ℝ) (hx : 0 < x) :
    L.GeneratorIntegrable A x ∧
    HasDerivAt (fun t => ∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand (Wbar A) t z ∂L.ν)
      (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand A x z ∂L.ν) x := by sorry
