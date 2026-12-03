-- Prove2me | Theorems.hex_b4.hex_11.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_alg_eq_of_support_05c820a48991
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_alg_eq_of_support_05c820a48991
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T02:27:12.20592+00:00
-- url     : https://prove2.me/theorems/b4112778-b241-554c-94c0-4167aebcec80
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage alg eq of support 05c820a48991: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage alg eq of support 05c820
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage alg eq of support 05c820a48991 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage alg eq of support 05c820a48991 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L21-L33

import Mathlib
import Definitions.hex_b7.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutPreimage
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutLiesOver
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_8b.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExpress
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor SegreFlagCutChartSection
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutPreimage

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_alg_eq_of_support_05c820a48991 {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (α β : MvPolynomial σ R →ₐ[R] A) (G : MvPolynomial σ R)
    (h : ∀ m ∈ G.support, ∀ p ∈ m.support, α (X p) = β (X p)) : α G = β G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutPreimage».«alg_eq_of_support» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_alg_eq_of_support_05c820a48991
