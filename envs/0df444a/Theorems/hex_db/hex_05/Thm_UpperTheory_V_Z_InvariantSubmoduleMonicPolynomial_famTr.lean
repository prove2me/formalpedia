-- Prove2me | Theorems.hex_db.hex_05.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_famTr
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.famTr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T03:57:52.617904+00:00
-- url     : https://prove2.me/theorems/db05b61f-6950-5b75-930d-73abdcf3be81
-- title:
--   Invariant Submodule Monic Polynomial: fam Tr
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the fam Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/SfiniteOfFinite.lean#L93-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/SfiniteOfFinite.lean#L93-L206

import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtBasic
import Definitions.hex_a9.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_Full
import Definitions.hex_36.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_TruncKer
import Definitions.hex_11.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_LamRep
import Definitions.hex_f7.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_OmMeas
import Definitions.hex_c7.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_OmBdReal
import Definitions.hex_5c.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TraceKer
import Definitions.hex_70.hex_29.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwAdj
import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
import Definitions.hex_e9.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QmapPres
import Definitions.hex_02.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtTw
import Definitions.hex_af.hex_42.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_NormLeOfSq
import Definitions.hex_4b.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KvCont
import Definitions.hex_10.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAe
import Definitions.hex_f9.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_HeckeP
import Definitions.hex_d4.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_PolyBdAll
import Definitions.hex_93.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_SfiniteOfFinite
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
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
set_option maxHeartbeats 1000000

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.famTr :
    ForAllC fun K _ _ μ _ _ _ _ _ D _ _ A A' => ∀ (θ : Twist μ) (a g : CC K (2 + 2)) (P : L2 μ →L[ℂ] L2 μ), IsOrthogonalProjectionTwoLines A.J A'.J P → θ.U ∘L P = P ∘L θ.U →
      (∀ (T : ℝ) (Λ : L2 μ →L[ℂ] L2 μ), 0 ≤ T → IsTrunc A.J A'.J T Λ → θ.U ∘L Λ = Λ ∘L θ.U) →
      IsLeftSmooth a → D.Hecke a → IsLeftSmooth (CuspidalProjection.ccStar g) → D.Hecke g → ∀ N' : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : CC K (2 + 2)) (M Λ : L2 μ →L[ℂ] L2 μ) (T : ℝ), 0 ≤ T → M ∘L P = P ∘L M → Rop μ f = Rop μ a ∘L M ∘L Rop μ g → IsTrunc A.J A'.J T Λ →
        IsTraceClass (Λ ∘L (Rop μ f ∘L θ.U) ∘L P ∘L Λ) ∧ ∃ w : RightCosetSpace (Gam K (2 + 2)) → ℂ, Integrable w (quotientMeasure (Gam K (2 + 2)) μ) ∧
          trace (Λ ∘L (Rop μ f ∘L θ.U) ∘L P ∘L Λ) = ∫ y, w y ∂quotientMeasure (Gam K (2 + 2)) μ ∧
          (∀ y, Om T (Quotient.out y) → w y = ⟪P (kv μ a (Quotient.out y)), M (P (kv μ (CuspidalProjection.ccStar g) (θ.e (Quotient.out y))))⟫_ℂ) ∧
          ∀ y, ¬ Om T (Quotient.out y) → ‖w y‖ ≤ C * (qht (Quotient.out y : G1 K (2 + 2)) ^ N')⁻¹ * ‖M‖ := by sorry
