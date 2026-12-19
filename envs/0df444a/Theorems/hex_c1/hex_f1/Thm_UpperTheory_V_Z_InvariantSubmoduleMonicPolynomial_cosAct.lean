-- Prove2me | Theorems.hex_c1.hex_f1.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_cosAct
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.cosAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:35:07.767776+00:00
-- url     : https://prove2.me/theorems/c1f167a2-c366-5e1a-9d49-58eec89ae838
-- title:
--   Invariant Submodule Monic Polynomial: cos Act
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the cos Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/CosAct.lean#L113-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/CosAct.lean#L113-L192

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_91.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_FinAct
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_PrjFix
import Definitions.hex_32.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_CosAct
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

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.cosAct :
    ForAllC fun K _ _ μ _ _ _ _ _ D d _ A A' => ∀ (Kf : Subgroup (AdelicGLn.FiniteAdelicGL K (2 + 2))), D.Level Kf → Kf ≤ AdelicGLn.integralFiniteGL K (2 + 2) →
      ∀ (h : AdelicGLn.FiniteAdelicGL K (2 + 2)) (Y : L2 μ →L[ℂ] L2 μ),
      Y = (∑ᶠ c ∈ {c : AdelicGLn.FiniteAdelicGL K (2 + 2) ⧸ Kf | ∃ k ∈ Kf, c = QuotientGroup.mk (k * h)}, rhoF μ c.out) ∘L prj (fixF μ Kf) →
      (∃ s, Act A.J Y s ∧ ∀ (z : ℂ) (v : Eu d) (x : G1 K (2 + 2)), flat z (A.sec (s z v)) x =
        ∑ᶠ c ∈ {c : AdelicGLn.FiniteAdelicGL K (2 + 2) ⧸ Kf | ∃ k ∈ Kf, c = QuotientGroup.mk (k * h)},
          flat z (A.sec v) (x * MultiplicityOne.finProj K (2 + 2) c.out)) ∧ ∀ P, IsOrthogonalProjectionTwoLines A.J A'.J P → Y ∘L P = P ∘L Y := by sorry
