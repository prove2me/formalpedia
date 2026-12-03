-- Prove2me | Theorems.hex_7c.hex_42.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_bind__sub_mem_of_ba7efb2a1b4c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_bind__sub_mem_of_ba7efb2a1b4c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:14:38.493377+00:00
-- url     : https://prove2.me/theorems/7c42f05f-7a05-5786-914f-e441b9fa1657
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section bind  sub mem of ba7efb2a1b4c: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section bind  sub mem o
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section bind  sub mem of ba7efb2a1b4c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section bind  sub mem of ba7efb2a1b4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionTools.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionTools.lean#L100-L112

import Mathlib
import Definitions.hex_90.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutChartSection
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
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
open MvPolynomial GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
variable {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type}
  {O : Type} [CommRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_bind__sub_mem_of_ba7efb2a1b4c {σ τ R : Type*} [CommRing R] (I : Ideal (MvPolynomial τ R))
    (g g' : σ → MvPolynomial τ R) (h : ∀ v, g' v - g v ∈ I) (q : MvPolynomial σ R) :
    bind₁ g' q - bind₁ g q ∈ I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutChartSection».«bind₁_sub_mem_of» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_bind__sub_mem_of_ba7efb2a1b4c
