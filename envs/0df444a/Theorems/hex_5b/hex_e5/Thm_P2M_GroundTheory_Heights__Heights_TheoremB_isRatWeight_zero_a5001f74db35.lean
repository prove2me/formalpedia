-- Prove2me | Theorems.hex_5b.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_isRatWeight_zero_a5001f74db35
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_isRatWeight_zero_a5001f74db35
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:54:43.435834+00:00
-- url     : https://prove2.me/theorems/5be599d7-4f6d-41e8-a8ff-e4bf9e49a000
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B is Rat Weight zero a5001f74db35: P2 M Ground Theory Heights  Heights Theorem B is Rat Weight zero a5001f74db35
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B is Rat Weight zero a5001f74db35 construction uses the P2 M Ground Theory Heights  Heights Theorem B is Rat Weight zero a5001f74db35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L752-L752
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L752-L752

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_isRatWeight_zero_a5001f74db35 : IsRatWeight d (0 : Weight d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«isRatWeight_zero» := P2M_GroundTheory_Heights__Heights_TheoremB_isRatWeight_zero_a5001f74db35
