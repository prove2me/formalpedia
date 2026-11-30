-- Prove2me | Theorems.hex_97.hex_3a.Thm_UpperTheory_V_Z_IntegralApplyAeEq_bandTC
-- name    : UpperTheory.V.Z.IntegralApplyAeEq.bandTC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:49:01.096614+00:00
-- url     : https://prove2.me/theorems/973a2fe6-7b4c-41c0-a3bd-f9bfae5a627d
-- title:
--   Integral Apply Ae Eq: band TC
-- statement:
--   The Integral Apply Ae Eq construction uses the band TC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/BandTC.lean#L40-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/BandTC.lean#L40-L121

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_20.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_BandHS
import Definitions.hex_cd.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_Imports
import Definitions.hex_c5.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_CarLaws
import Definitions.hex_05.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_AvApprox
import Definitions.hex_b6.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_AvSpec
import Definitions.hex_d2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ProjLaws
import Definitions.hex_96.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ConvAdj
import Definitions.hex_a7.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_BandTC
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

theorem UpperTheory.V.Z.IntegralApplyAeEq.bandTC :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] (M : Sc H V W) (X : H →L[ℂ] H) (κ : ℝ → V →L[ℂ] W), Ker κ → M.Carries X κ → ∀ (ψ : ℝ → ℝ) (δ a b : ℝ), Bump ψ (-δ) 0 → a ≤ b →
      IsTraceClass ((M.F.av (fun t => (ψ t : ℂ)) ∘L X) ∘L M.P (Ioc a b)) ∧ IsTraceClass (M.P' (Ioc a b) ∘L (M.F.av (fun t => (ψ t : ℂ)) ∘L X)) ∧
      IsTraceClass ((M.F.av (fun t => (ψ t : ℂ)) ∘L X) ∘L M.P' (Ioc a b)) ∧
      trace ((M.F.av (fun t => (ψ t : ℂ)) ∘L X) ∘L M.P (Ioc a b)) = ∫ y in a..b, ∑ i, M.cor (fun x => (ψ x : ℂ)) (stdOrthonormalBasis ℂ V i) (kv κ (stdOrthonormalBasis ℂ V i)) (2 * y) ∧
      trace (M.P' (Ioc a b) ∘L (M.F.av (fun t => (ψ t : ℂ)) ∘L X)) =
        conj (∫ y in a..b, ∑ j, M.swap.cor (fun x => (ψ (-x) : ℂ)) (stdOrthonormalBasis ℂ W j) (kv (sharp κ) (stdOrthonormalBasis ℂ W j)) (2 * y)) := by sorry
