-- Prove2me | Theorems.hex_9c.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_blowUpOf_of_isMultiHomog_79e027f6334b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_blowUpOf_of_isMultiHomog_79e027f6334b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:12:29.814949+00:00
-- url     : https://prove2.me/theorems/9cfe5898-8d6f-5a52-86f1-8e31d8e51263
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR mem blow Up Of of is Multi Homog 79e027f6334b: P2 M Ground Theory Heights  Heights Numbers DVR mem blow Up Of of is Multi Homog 79e027f6334b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR mem blow Up Of of is Multi Homog 79e027f6334b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR mem blow Up Of of is Multi Homog 79e027f6334b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L60-L63

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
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
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_blowUpOf_of_isMultiHomog_79e027f6334b {P : Ideal (MRing ι R)} {u : J → MRing ι R}
    {G : MRing (extIdx ι J) R} {b : Option K → ℕ} (hG : IsMultiHomog G b) (h : blowUpEval P u G = 0) :
    G ∈ blowUpOf P u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«mem_blowUpOf_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_blowUpOf_of_isMultiHomog_79e027f6334b
