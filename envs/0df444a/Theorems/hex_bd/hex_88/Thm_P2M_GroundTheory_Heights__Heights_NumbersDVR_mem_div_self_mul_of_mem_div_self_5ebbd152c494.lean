-- Prove2me | Theorems.hex_bd.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_div_self_mul_of_mem_div_self_5ebbd152c494
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_div_self_mul_of_mem_div_self_5ebbd152c494
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:11:59.606459+00:00
-- url     : https://prove2.me/theorems/bd888e30-c875-58f1-8e46-c595f385dacd
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR mem div self mul of mem div self 5ebbd152c494: P2 M Ground Theory Heights  Heights Numbers DVR mem div self mul of mem div self 5ebbd152c494
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR mem div self mul of mem div self 5ebbd152c494 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR mem div self mul of mem div self 5ebbd152c494 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpColonFinite.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpColonFinite.lean#L26-L34

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_39.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpColonFinite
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
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_div_self_mul_of_mem_div_self_5ebbd152c494 {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    {P : Submodule A L} (Q : Submodule A L) {f : L} (hf : f ∈ P / P) : f ∈ (P * Q) / (P * Q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«mem_div_self_mul_of_mem_div_self» := P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_div_self_mul_of_mem_div_self_5ebbd152c494
