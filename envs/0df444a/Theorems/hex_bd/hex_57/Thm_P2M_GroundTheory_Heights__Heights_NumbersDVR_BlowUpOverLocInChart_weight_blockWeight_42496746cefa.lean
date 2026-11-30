-- Prove2me | Theorems.hex_bd.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_weight_blockWeight_42496746cefa
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_weight_blockWeight_42496746cefa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:17:35.815745+00:00
-- url     : https://prove2.me/theorems/bd572ca7-ff49-5684-a310-558e19672f50
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart weight block Weight 42496746cefa: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart weight block Weigh
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart weight block Weight 42496746cefa construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart weight block Weight 42496746cefa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L21-L31

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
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
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
variable {R : Type*} [CommRing R] {κ : Type*} [DecidableEq κ] {E : κ → Type*}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_weight_blockWeight_42496746cefa (d : (Σ o, E o) →₀ ℕ) :
    Finsupp.weight (blockWeight E) d = ⇑(d.mapDomain Sigma.fst) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpOverLocInChart».«weight_blockWeight» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_weight_blockWeight_42496746cefa
