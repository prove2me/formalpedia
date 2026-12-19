-- Prove2me | Theorems.hex_59.hex_bb.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_truncKer
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.truncKer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T03:56:39.484662+00:00
-- url     : https://prove2.me/theorems/59bb6953-7d2f-5027-9ce5-22c92d114aa9
-- title:
--   Invariant Submodule Monic Polynomial: trunc Ker
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the trunc Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/TruncKer.lean#L25-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/TruncKer.lean#L25-L101

import Definitions.hex_a9.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_Full
import Definitions.hex_05.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_SumShift
import Definitions.hex_af.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_MainBd
import Definitions.hex_11.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_LamRep
import Definitions.hex_c7.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_OmBdReal
import Definitions.hex_f7.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_OmMeas
import Definitions.hex_af.hex_42.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_NormLeOfSq
import Definitions.hex_12.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_HsOfKer
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtBasic
import Definitions.hex_d4.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_PolyBdAll
import Definitions.hex_36.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_TruncKer
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.K
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.truncKer :
    ForAllC fun K _ _ μ _ _ _ _ _ D _ _ A A' => ∀ (a : CC K (2 + 2)) (P : L2 μ →L[ℂ] L2 μ), IsOrthogonalProjectionTwoLines A.J A'.J P → IsLeftSmooth a → D.Hecke a →
      ∃ kk : ℝ → G1 K (2 + 2) → L2 μ, (∀ T, ∀ γ ∈ Gam K (2 + 2), ∀ x, kk T (γ * x) = kk T x) ∧ (∀ T x, Om T x → kk T x = P (kv μ a x)) ∧
        (∀ N' : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T x, 0 ≤ T → ¬ Om T x → ‖kk T x‖ ≤ C * (qht x ^ N')⁻¹) ∧
        (∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ T x, 0 ≤ T → ‖kk T x‖ ≤ C * qht x ^ N) ∧
        ∀ T Λ, 0 ≤ T → IsTrunc A.J A'.J T Λ → (∃ B : ℝ, ∀ x, ‖kk T x‖ ≤ B) ∧
          StronglyMeasurable (fun y : RightCosetSpace (Gam K (2 + 2)) => kk T (Quotient.out y)) ∧ IsHilbertSchmidt (Λ ∘L Rop μ a ∘L P) ∧
          ∀ φ, ((Λ ∘L Rop μ a ∘L P) φ : RightCosetSpace (Gam K (2 + 2)) → ℂ) =ᵐ[quotientMeasure (Gam K (2 + 2)) μ] fun y => ⟪kk T (Quotient.out y), φ⟫_ℂ := by sorry
