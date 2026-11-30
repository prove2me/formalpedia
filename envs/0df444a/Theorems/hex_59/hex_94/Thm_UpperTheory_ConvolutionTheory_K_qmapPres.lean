-- Prove2me | Theorems.hex_59.hex_94.Thm_UpperTheory_ConvolutionTheory_K_qmapPres
-- name    : UpperTheory.ConvolutionTheory.K.qmapPres
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:41.552132+00:00
-- url     : https://prove2.me/theorems/5994274b-bc5f-5c25-b020-6e013aa4e778
-- title:
--   K: qmap Pres
-- statement:
--   The K construction uses the qmap Pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/QmapPres.lean#L5-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/QmapPres.lean#L5-L44

import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_e9.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QmapPres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.RightCosetSpace

theorem UpperTheory.ConvolutionTheory.K.qmapPres :
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
      (μ : Measure G) [μ.IsHaarMeasure] (e : G ≃ₜ* G), (∀ g, e g ∈ Γ ↔ g ∈ Γ) → MeasurePreserving e μ μ →
      (∀ x : G, mk Γ (e (Quotient.out (mk Γ x))) = mk Γ (e x)) ∧
      MeasurePreserving (fun y : RightCosetSpace Γ => mk Γ (e (Quotient.out y))) (quotientMeasure Γ μ) (quotientMeasure Γ μ) := by sorry
