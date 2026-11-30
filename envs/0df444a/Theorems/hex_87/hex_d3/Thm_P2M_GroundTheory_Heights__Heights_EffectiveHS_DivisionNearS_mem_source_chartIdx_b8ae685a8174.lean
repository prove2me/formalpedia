-- Prove2me | Theorems.hex_87.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_mem_source_chartIdx_b8ae685a8174
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_mem_source_chartIdx_b8ae685a8174
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:55:42.202387+00:00
-- url     : https://prove2.me/theorems/87d3599e-0bca-51f8-b8ad-a675d91b5b90
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S mem source chart Idx b8ae685a8174: P2 M Ground Theory Heights  Heights Effective HS Division Near S mem source chart Idx b8ae685a8174
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S mem source chart Idx b8ae685a8174 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S mem source chart Idx b8ae685a8174 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L20-L22

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_mem_source_chartIdx_b8ae685a8174 {U : Type} [TopologicalSpace U] (A : FinHolAtlas D U) (x : U) :
    x ∈ (A.chart (chartIdx A x)).source := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«mem_source_chartIdx» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_mem_source_chartIdx_b8ae685a8174
