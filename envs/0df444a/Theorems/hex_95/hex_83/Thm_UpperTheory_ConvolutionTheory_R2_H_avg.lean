-- Prove2me | Theorems.hex_95.hex_83.Thm_UpperTheory_ConvolutionTheory_R2_H_avg
-- name    : UpperTheory.ConvolutionTheory.R2.H.avg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:40:38.38903+00:00
-- url     : https://prove2.me/theorems/95832b29-9917-5f9a-949d-ae7f4be4658b
-- title:
--   H: avg
-- statement:
--   The H construction uses the avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/Imports.lean#L9-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/Imports.lean#L9-L53

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
import Definitions.hex_92.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.H.avg :
    ∀ (H M : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [AddCommGroup M] [Module ℂ M]
      (ρ : H →* Module.End ℂ M) (x : M), (∀ᶠ h in 𝓝 (1 : H), ρ h x = x) →
      ∃ s : Finset H, s.Nonempty ∧ ∀ h, ρ h (∑ k ∈ s, ρ k x) = ∑ k ∈ s, ρ k x := by sorry
