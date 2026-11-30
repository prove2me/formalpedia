-- Prove2me | Theorems.hex_60.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_zero_mem_KSet_rankTwo_any_066f7ce40144
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_zero_mem_KSet_rankTwo_any_066f7ce40144
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:01:28.281093+00:00
-- url     : https://prove2.me/theorems/60fd0504-e862-4e66-8ec7-4ff27a4f20e8
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B zero mem KSet rank Two any 066f7ce40144: P2 M Ground Theory Heights  Heights Theorem B zero mem KSet rank Two any 066f7ce40144
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B zero mem KSet rank Two any 066f7ce40144 construction uses the P2 M Ground Theory Heights  Heights Theorem B zero mem KSet rank Two any 066f7ce40144 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L742-L750
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L742-L750

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
attribute [instance] VolumeSystem.compFintype VolumeSystem.clGroup VolumeSystem.clModule

theorem P2M_GroundTheory_Heights__Heights_TheoremB_zero_mem_KSet_rankTwo_any_066f7ce40144 (c0 : ℝ) : (0 : Weight d1) ∈ KSet d1 0 c0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«zero_mem_KSet_rankTwo_any» := P2M_GroundTheory_Heights__Heights_TheoremB_zero_mem_KSet_rankTwo_any_066f7ce40144
