-- Prove2me | Theorems.hex_4e.hex_ed.Thm_Renaud2019_Parisian_Bridges_causalScaleConvolutionOfPrimitive
-- name    : Renaud2019.Parisian.Bridges.causalScaleConvolutionOfPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:59:13.209195+00:00
-- url     : https://prove2.me/theorems/4eed9f7d-341e-5460-a2cc-3da902e9999b
-- title:
--   Positive generator of a causal scale convolution
-- statement:
--   Commute the generator through a nonnegative smooth causal weight to turn unit forcing of the first primitive into the integral of the weight.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_85.hex_33.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionRegularity
import Theorems.hex_eb.hex_0a.Thm_Noba2018_Periodic_Bridges_causalConvolutionSecondDerivative
import Theorems.hex_60.hex_c3.Thm_Noba2018_Periodic_Bridges_causalConvolutionGaussianJet
import Theorems.hex_68.hex_18.Thm_Noba2018_Periodic_Bridges_causalConvolutionFixedWindow
import Theorems.hex_85.hex_f1.Thm_Noba2018_Periodic_Bridges_causalPrimitiveJumpCommute
import Theorems.hex_07.hex_5b.Thm_Noba2018_Periodic_Bridges_causalPrimitiveGeneratorCommute
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_d6.hex_de.Thm_Noba2018_Periodic_Bridges_scalePrimitiveJumpSign
import Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
import Theorems.hex_b8.hex_0c.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology Interval
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.causalScaleConvolutionOfPrimitive {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (d : ℝ)
    (V : ℝ → ℝ) (hV : IsScaleFunction L d V) (hVC : ContDiffOn ℝ 1 V (Ioi 0))
    (hV0 : 0 < L.σ → V 0 = 0)
    (hForce : ∀ t > 0, discountedGenerator L d (Wbar V) t = 1)
    (ρ ρ' : ℝ → ℝ) (hρM : Measurable ρ) (hρn : ∀ t ≥ 0, 0 ≤ ρ t)
    (hρ : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t) (hρ' : ContinuousOn ρ' (Ici 0))
    (s : ℝ) (hs : 0 < s) :
    let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x, ρ u*Wbar V (x-u)
    L.GeneratorIntegrable C s ∧ discountedGenerator L d C s = ∫ u in Ioo (0:ℝ) s, ρ u := by sorry
