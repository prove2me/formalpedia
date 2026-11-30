-- Prove2me | Theorems.hex_d7.hex_b4.Thm_UpperTheory_V_Z_IntegralApplyAeEq_cutLaws
-- name    : UpperTheory.V.Z.IntegralApplyAeEq.cutLaws
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:55:39.978194+00:00
-- url     : https://prove2.me/theorems/d7b41e04-9a8d-5aee-9b1e-b2421ed50f05
-- title:
--   Integral Apply Ae Eq: cut Laws
-- statement:
--   The Integral Apply Ae Eq construction uses the cut Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/CutLaws.lean#L8-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/CutLaws.lean#L8-L62

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_e6.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_CutSpec
import Definitions.hex_28.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_CutLaws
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

theorem UpperTheory.V.Z.IntegralApplyAeEq.cutLaws :
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] (s t : Set ℝ), MeasurableSet s → MeasurableSet t →
      cut V s ∘L cut V t = cut V (s ∩ t) ∧ IsSelfAdjoint (cut V s) ∧ (Disjoint s t → cut V (s ∪ t) = cut V s + cut V t) ∧ cut V univ = 1 ∧ cut V ∅ = 0 ∧
      (∀ u, ‖cut V s u‖ ≤ ‖u‖) ∧ (∀ a : ℝ, sh V a ∘L cut V s = cut V ((fun x => x + a) ⁻¹' s) ∘L sh V a) ∧
      (∀ u : L V, cut V s u = u ↔ ∀ᵐ x : ℝ, x ∉ s → u x = 0) ∧ ∀ u : L V, ‖cut V s u‖ ^ 2 = ∫ x in s, ‖u x‖ ^ 2 := by sorry
