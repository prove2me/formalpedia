-- Prove2me | Theorems.hex_c2.hex_13.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_coneMap_monomial_isWeightedHomogeneous_3b669900eb41
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_coneMap_monomial_isWeightedHomogeneous_3b669900eb41
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:14:38.219076+00:00
-- url     : https://prove2.me/theorems/c213b993-11d8-5a39-85eb-004748c412bd
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section cone Map monomial is Weighted Homogeneous 3b669900eb41: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Char
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section cone Map monomial is Weighted Homogeneous 3b669900eb41 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section cone Map monomial is Weighted Homogeneous 3b669900eb41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionTools.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionTools.lean#L22-L29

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
variable {O : Type} [CommRing O] {Φ : Type} [Field Φ] [Algebra O Φ] {K : Type} [DecidableEq K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_coneMap_monomial_isWeightedHomogeneous_3b669900eb41 (z : (Σ k, ι k) → Φ) (d : (Σ k, ι k) →₀ ℕ) (a : O) :
    IsWeightedHomogeneous (coneWeight K) (pointConeMap O z (monomial d a))
      (Finsupp.weight (blockWeight ι) d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutChartSection».«coneMap_monomial_isWeightedHomogeneous» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_coneMap_monomial_isWeightedHomogeneous_3b669900eb41
