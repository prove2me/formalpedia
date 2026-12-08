-- Prove2me | Theorems.hex_9b.hex_d9.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionPositiveGenerator
-- name    : Noba2018.Periodic.Bridges.causalScaleConvolutionPositiveGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:56:45.367484+00:00
-- url     : https://prove2.me/theorems/9bd99061-18cf-5758-a101-fbf1aed8fa06
-- title:
--   Generator of the Centered Causal Scale Convolution
-- statement:
--   Commute the actual scale primitive generator through its finite causal convolution, including the Gaussian boundary term and the sign-separated jump integral.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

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
import Theorems.hex_3e.hex_d4.Thm_Noba2018_Periodic_Bridges_firstScalePrimitiveNoStanding
import Theorems.hex_b8.hex_0c.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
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

theorem Noba2018.Periodic.Bridges.causalScaleConvolutionPositiveGenerator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : RiskModel L) (d : ℝ) (hd : 0 < d)
    (V : ℝ → ℝ) (hV : IsScaleFunction L d V) (hVC : ContDiffOn ℝ 1 V (Ioi 0))
    (ρ ρ' : ℝ → ℝ) (hρM : Measurable ρ) (hρn : ∀ t ≥ 0, 0 ≤ ρ t)
    (hρ : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t) (hρ' : ContinuousOn ρ' (Ici 0))
    (s : ℝ) (hs : 0 < s) :
    let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x, ρ u*Wbar V (x-u)
    L.GeneratorIntegrable C s ∧ discountedGenerator L d C s = ∫ u in Ioo (0:ℝ) s, ρ u := by sorry
