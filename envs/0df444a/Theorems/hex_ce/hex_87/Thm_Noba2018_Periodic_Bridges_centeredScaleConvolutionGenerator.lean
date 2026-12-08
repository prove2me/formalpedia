-- Prove2me | Theorems.hex_ce.hex_87.Thm_Noba2018_Periodic_Bridges_centeredScaleConvolutionGenerator
-- name    : Noba2018.Periodic.Bridges.centeredScaleConvolutionGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T21:05:15.505486+00:00
-- url     : https://prove2.me/theorems/ce871dae-4fe4-577f-b93f-c9f0f3f5c736
-- title:
--   At-Barrier Generator of Centered Scale Convolution
-- statement:
--   Specialize the causal generator equation to the derivative of the positive-shifted scale; the finite convolution gives the exact difference in scale values and vanishes at and below the barrier.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_7b.hex_ef.Thm_Noba2018_Periodic_Bridges_shiftedCausalGenerator
import Theorems.hex_9b.hex_d9.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionPositiveGenerator
import Theorems.hex_6a.hex_fc.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionOriginJets
import Theorems.hex_85.hex_33.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionRegularity
import Theorems.hex_e4.hex_74.Thm_Noba2018_Periodic_Bridges_centeredConvolutionAsCausalPrimitive
import Theorems.hex_5c.hex_74.Thm_Noba2018_Periodic_wbarNonpositive
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.centeredScaleConvolutionGenerator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : RiskModel L) (d : ℝ) (hd : 0 < d) (W V : ℝ → ℝ)
    (hV : IsScaleFunction L d V) (hV1 : ContDiffOn ℝ 1 V (Ioi 0))
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) (hWm : MonotoneOn W (Ici 0))
    (b x : ℝ) (hb : 0 < b) :
    let H (z : ℝ) := Noba2018.Periodic.convolution W V b z-W b*Wbar V (z-b)
    L.GeneratorIntegrable H x ∧
    discountedGenerator L d H x = (if x ≤ b then 0 else W x-W b) ∧
    Differentiable ℝ H ∧ (0 < L.σ → Differentiable ℝ (deriv H)) := by sorry
