-- Prove2me | Theorems.hex_77.hex_f6.Thm_UpperTheory_pseudoEisenstein_section_pfun_inBand_slices_reps
-- name    : UpperTheory.pseudoEisenstein_section_pfun_inBand_slices_reps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:41:30.928774+00:00
-- url     : https://prove2.me/theorems/77f6f744-749e-5548-9b8f-e6c3a286fd1e
-- title:
--   Upper Theory: pseudo Eisenstein section pfun in Band slices reps
-- statement:
--   The Upper Theory construction uses the pseudo Eisenstein section pfun in Band slices reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/PseudoEisensteinSectionPfunInBandSlicesReps.lean#L45-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/PseudoEisensteinSectionPfunInBandSlicesReps.lean#L45-L129

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_48.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SecFun
import Definitions.hex_39.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SecCrit
import Definitions.hex_65.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BfFun
import Definitions.hex_1d.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_ThBasic
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_46.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BlkInvVal
import Definitions.hex_c9.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_DenseCc
import Definitions.hex_d8.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PseudoEisensteinSectionPfunInBandSlicesReps
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem UpperTheory.pseudoEisenstein_section_pfun_inBand_slices_reps :
    ∀ {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (μ : Measure (G1 K (2 + 2))) [μ.IsHaarMeasure] (μ₂ : Measure (G1 K 2)) [μ₂.IsHaarMeasure] (τ₁ τ₂ : Submodule ℂ (L2 μ₂)) (D : TypeDat K (2 + 2)) {d : ℕ} (A : Line μ τ₁ τ₂ D d), CuspIrr μ₂ τ₁ → CuspIrr μ₂ τ₂ →
          ∀ (u : ℝ → Eu d) (F : G1 K (2 + 2) → ℂ), Continuous u → HasCompactSupport u → (∀ g, F g = Complex.exp (2 * (HH g : ℂ)) * A.sec (u (HH g)) g) →
            PFun F ∧ InBand F ∧ Slices τ₁ τ₂ F ∧ ∀ U : L (Eu d), (∀ᵐ x : ℝ, U x = u x) → Reps μ (A.J U) (th F) := by sorry
