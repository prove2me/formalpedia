-- Prove2me | Theorems.hex_d3.hex_b8.Thm_GlobalTheory_IntSmulIsIntegral_exists_int_smul_isIntegral
-- name    : GlobalTheory.IntSmulIsIntegral.exists_int_smul_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:37:47.911175+00:00
-- url     : https://prove2.me/theorems/d3b8f48c-8b61-47c3-b34c-6591f18a0a2a
-- title:
--   Int Smul Is Integral: exists int smul is Integral
-- statement:
--   The Int Smul Is Integral construction uses the exists int smul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntSmulIsIntegral.lean#L5-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntSmulIsIntegral.lean#L5-L9

import Mathlib
import Definitions.hex_9d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntSmulIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntSmulIsIntegral

theorem GlobalTheory.IntSmulIsIntegral.exists_int_smul_isIntegral {E : Type} [Field E] [NumberField E] (a : E) :
    ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • a) := by sorry
