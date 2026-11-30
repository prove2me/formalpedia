-- Prove2me | Theorems.hex_65.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_zero_b3982436a72b
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_zero_b3982436a72b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:36.668837+00:00
-- url     : https://prove2.me/theorems/65b40b62-2d4e-551e-b65e-b84c9566785d
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B sample System zero b3982436a72b: P2 M Ground Theory Heights  Heights Theorem B sample System zero b3982436a72b
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B sample System zero b3982436a72b construction uses the P2 M Ground Theory Heights  Heights Theorem B sample System zero b3982436a72b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L720-L722
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L720-L722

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_zero_b3982436a72b (B : ℤ) : (sampleSystem 0 le_rfl).P B = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«sampleSystem_zero» := P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_zero_b3982436a72b
