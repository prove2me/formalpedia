-- Prove2me | Theorems.hex_c0.hex_29.Thm_UpperTheory_V_Z_IntegralApplyAeEq_projLaws
-- name    : UpperTheory.V.Z.IntegralApplyAeEq.projLaws
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:25:34.075102+00:00
-- url     : https://prove2.me/theorems/c0294015-4c83-5131-9bf5-6c726d421da6
-- title:
--   Integral Apply Ae Eq: proj Laws
-- statement:
--   The Integral Apply Ae Eq construction uses the proj Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/ProjLaws.lean#L37-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/ProjLaws.lean#L37-L86

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_28.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_CutLaws
import Definitions.hex_48.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ShNull
import Definitions.hex_b6.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_AvSpec
import Definitions.hex_d2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ProjLaws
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

theorem UpperTheory.V.Z.IntegralApplyAeEq.projLaws :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] (M : Sc H V W), M.F.Null ∧ M.swap.swap.F.U = M.F.U ∧ (∀ s, M.swap.P' s = M.P s) ∧ (∀ T T', M.swap.abelian₂ T' T = M.abelian₂ T T') ∧
      (∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t → M.P s ∘L M.P t = M.P (s ∩ t) ∧ IsSelfAdjoint (M.P s) ∧ ‖M.P s‖ ≤ 1 ∧
        (Disjoint s t → M.P (s ∪ t) = M.P s + M.P t) ∧ ∀ a : ℝ, M.F.U a ∘L M.P s = M.P ((fun x => x + a) ⁻¹' s) ∘L M.F.U a ∧
          M.F.U a ∘L M.P' s = M.P' ((fun x => x - a) ⁻¹' s) ∘L M.F.U a) ∧ M.P ∅ = 0 ∧ M.P univ = 1 ∧
      ∀ T T', 2 * M.T₀ ≤ T + T' → M.P (Ioi T) ∘L M.P' (Ioi T') = 0 ∧ M.P' (Ioi T') ∘L M.P (Ioi T) = 0 ∧
        M.abelian₂ T T' ∘L M.abelian₂ T T' = M.abelian₂ T T' ∧ IsSelfAdjoint (M.abelian₂ T T') ∧ ‖M.abelian₂ T T'‖ ≤ 1 ∧
        M.abelian₂ T T' ∘L M.P (Ioi T) = 0 ∧ M.P (Ioi T) ∘L M.abelian₂ T T' = 0 ∧ M.abelian₂ T T' ∘L M.P' (Ioi T') = 0 ∧ M.P' (Ioi T') ∘L M.abelian₂ T T' = 0 := by sorry
