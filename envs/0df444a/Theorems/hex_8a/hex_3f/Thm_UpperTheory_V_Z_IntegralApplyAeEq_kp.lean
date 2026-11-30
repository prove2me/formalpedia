-- Prove2me | Theorems.hex_8a.hex_3f.Thm_UpperTheory_V_Z_IntegralApplyAeEq_kp
-- name    : UpperTheory.V.Z.IntegralApplyAeEq.kp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:47:56.047134+00:00
-- url     : https://prove2.me/theorems/8a3fd7c8-1be6-400a-8f94-59ab90a8c1c9
-- title:
--   Integral Apply Ae Eq: kp
-- statement:
--   The Integral Apply Ae Eq construction uses the kp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/ContAdj.lean#L133-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/ContAdj.lean#L133-L148

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_3a.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ContAdj
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology UpperTheory.V.Z.IntegralApplyAeEq
open scoped InnerProductSpace FourierTransform ComplexConjugate

theorem UpperTheory.V.Z.IntegralApplyAeEq.kp :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] (J : L V ≃ₗᵢ[ℂ] H) (a b : ℝ) (k k' : ℝ → V →L[ℂ] H) (Y Y' : H →L[ℂ] H), a ≤ b → Continuous k → Continuous k' →
      (∀ u : L V, Y (J u) = ∫ y in Ioc a b, k y (u y)) → (∀ u : L V, Y' (J u) = ∫ y in Ioc a b, k' y (u y)) →
      IsHilbertSchmidt Y ∧ hsNorm Y ^ 2 = ∫ y in a..b, ∑ i, ‖k y (stdOrthonormalBasis ℂ V i)‖ ^ 2 ∧
        trace (ContinuousLinearMap.adjoint Y' ∘L Y) = ∫ y in a..b, ∑ i, ⟪k' y (stdOrthonormalBasis ℂ V i), k y (stdOrthonormalBasis ℂ V i)⟫_ℂ := by sorry
