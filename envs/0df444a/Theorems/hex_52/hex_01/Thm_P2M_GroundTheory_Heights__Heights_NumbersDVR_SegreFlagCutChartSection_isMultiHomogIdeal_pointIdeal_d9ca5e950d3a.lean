-- Prove2me | Theorems.hex_52.hex_01.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_isMultiHomogIdeal_pointIdeal_d9ca5e950d3a
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_isMultiHomogIdeal_pointIdeal_d9ca5e950d3a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:14:38.20378+00:00
-- url     : https://prove2.me/theorems/52018dde-dfa3-587b-8132-7b5c7ebb5a15
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section is Multi Homog Ideal point Ideal d9ca5e950d3a: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section is Multi Homog Ideal point Ideal d9ca5e950d3a construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section is Multi Homog Ideal point Ideal d9ca5e950d3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionTools.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionTools.lean#L45-L50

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_isMultiHomogIdeal_pointIdeal_d9ca5e950d3a (z : (Σ k, ι k) → Φ) : IsMultiHomogIdeal (pointIdeal O z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutChartSection».«isMultiHomogIdeal_pointIdeal» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_isMultiHomogIdeal_pointIdeal_d9ca5e950d3a
