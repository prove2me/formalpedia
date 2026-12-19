-- Prove2me | Theorems.hex_58.hex_f3.Thm_UpperTheory_ConvolutionTheory_L1_TY_GA_rhoL
-- name    : UpperTheory.ConvolutionTheory.L1.TY.GA_rhoL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T02:29:30.382514+00:00
-- url     : https://prove2.me/theorems/58f32401-250c-55f0-ab90-6dcaad672d33
-- title:
--   TY: GA rho L
-- statement:
--   The TY construction uses the GA rho L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TwistYA.lean#L229-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TwistYA.lean#L229-L230

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_bf.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactorAlt
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_f8.hex_30.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_FinTens
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_16.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OpBasics
import Definitions.hex_43.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistYA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate InnerProductSpace Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.L1.TY
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {J : ∀ w : Pl K, Subgroup (Gw n w)} {χ : ∀ w : Pl K, Gw n w → ℂ}

theorem UpperTheory.ConvolutionTheory.L1.TY.GA_rhoL {A : Set (Pl K)} {v : Pl K} (hv : v ∉ A) (g : Gw n v) : Commute (rhoL μ v g) (prj (GA μ J χ A)) := by sorry
