-- Prove2me | Theorems.hex_79.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_midDeg_pullDeg_dd2196f98244
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_midDeg_pullDeg_dd2196f98244
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:03:23.978047+00:00
-- url     : https://prove2.me/theorems/79b4e41c-920f-5083-a01f-b834d7a62084
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt mid Deg pull Deg dd2196f98244: P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt mid Deg pull Deg dd21
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt mid Deg pull Deg dd2196f98244 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt mid Deg pull Deg dd2196f98244 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinRight.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinRight.lean#L17-L20

import Mathlib
import Definitions.hex_b5.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ExSubAlt
import Definitions.hex_3f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTail
import Definitions.hex_4a.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisTail
import Definitions.hex_92.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreTer
import Definitions.hex_f5.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagModelJoinRight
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
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord pullDeg liftVar midDeg midVar FlagModel)
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagModelJoinRightAlt
variable {K K' K₂ : Type} {ι : K → Type} {ι' : K' → Type} {ι₂ : K₂ → Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_midDeg_pullDeg_dd2196f98244 (a : K → ℤ) :
    midDeg (K₂ := K₂) (pullDeg (K' := K') a) = pullDeg (K' := K₂ ⊕ K') a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagModelJoinRightAlt».«midDeg_pullDeg» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_midDeg_pullDeg_dd2196f98244
