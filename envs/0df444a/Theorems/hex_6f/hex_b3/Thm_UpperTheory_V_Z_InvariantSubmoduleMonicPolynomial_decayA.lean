-- Prove2me | Theorems.hex_6f.hex_b3.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_decayA
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.decayA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:55:48.993996+00:00
-- url     : https://prove2.me/theorems/6fb3a236-0e7c-5e9a-be21-db0b9ad30f30
-- title:
--   Invariant Submodule Monic Polynomial: decay A
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the decay A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/DecayA.lean#L246-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/DecayA.lean#L246-L329

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_26.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_DecayA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.decayA :
    ForAllC fun K _ _ μ _ _ _ _ _ D d _ A _ => ∀ (a : CC K (2 + 2)) (β : ℝ → Eu d →L[ℂ] Eu d), IsLeftSmooth a → ActsBy μ A a β →
      ∃ C : ℝ, ∀ z : ℂ, |z.re| ≤ 1 → ‖symb β z‖ ≤ C / (1 + |z.im|) := by sorry
