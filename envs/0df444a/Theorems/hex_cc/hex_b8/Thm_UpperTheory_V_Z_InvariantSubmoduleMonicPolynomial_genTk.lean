-- Prove2me | Theorems.hex_cc.hex_b8.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_genTk
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.genTk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:21:13.638222+00:00
-- url     : https://prove2.me/theorems/ccb836b6-1a0f-5bde-9679-6796391a8703
-- title:
--   Invariant Submodule Monic Polynomial: gen Tk
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the gen Tk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/FixOfLevel.lean#L63-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/FixOfLevel.lean#L63-L116

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_91.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_FinAct
import Definitions.hex_89.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_ActLaws
import Definitions.hex_b2.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_CtZero
import Definitions.hex_50.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopLevel
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_97.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_FixOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci PositivityTheory.Rg.Fx
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
open scoped InnerProductSpace Pointwise

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.genTk :
    ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {μ : Measure (normOneGL E (2 + 2))} [μ.IsHaarMeasure] {θ : Twist μ} {𝔢 : Side θ 2} (𝔵 : Fam 𝔢) (w : Pl E), w ∉ 𝔢.S → ∀ i : Fin (2 + 2),
      (∃ s, Act 𝔵.A'.J (Tsph μ w i) s) ∧ Tsph μ w i ∘L 𝔵.P = 𝔵.P ∘L Tsph μ w i := by sorry
