-- Prove2me | Theorems.hex_4b.hex_6a.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_finAct
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.finAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:33:34.289562+00:00
-- url     : https://prove2.me/theorems/4b6ab57d-324c-56da-b9d2-fc2df2398840
-- title:
--   Invariant Submodule Monic Polynomial: fin Act
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the fin Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/FinAct.lean#L196-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/FinAct.lean#L196-L210

import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_RepsRight
import Definitions.hex_47.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_LocFin
import Definitions.hex_c9.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_DenseCc
import Definitions.hex_f9.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_HeckeP
import Definitions.hex_91.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_FinAct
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

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.finAct :
    ForAllC fun K _ _ μ _ _ _ _ _ D d _ A A' => ∀ (Kf : Subgroup (AdelicGLn.FiniteAdelicGL K (2 + 2))), D.Level Kf → Kf ≤ AdelicGLn.integralFiniteGL K (2 + 2) →
      ∀ (m : Measure (AdelicGLn.FiniteAdelicGL K (2 + 2))) [m.IsHaarMeasure] (e : TF K (2 + 2)), (∀ k ∈ Kf, ∀ h, e (k * h) = e h ∧ e (h * k) = e h) →
      (∃ s, Act A.J (Ofin μ m e) s ∧ ∀ (z : ℂ) (v : Eu d) (x : G1 K (2 + 2)),
        ∫ h, e h * flat z (A.sec v) (x * MultiplicityOne.finProj K (2 + 2) h) ∂m = flat z (A.sec (s z v)) x) ∧
      ∀ P, IsOrthogonalProjectionTwoLines A.J A'.J P → Ofin μ m e ∘L P = P ∘L Ofin μ m e := by sorry
