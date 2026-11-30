-- Prove2me | Theorems.hex_65.hex_3c.Thm_GlobalTheory_preTilt_isLocalRing
-- name    : GlobalTheory.preTilt_isLocalRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:39.948358+00:00
-- url     : https://prove2.me/theorems/653c2ed6-ac08-4e9a-84f6-d0e38cfd74dc
-- title:
--   Global Theory: pre Tilt is Local Ring
-- statement:
--   The Global Theory construction uses the pre Tilt is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectionIsUnitOfCoeffZero.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectionIsUnitOfCoeffZero.lean#L8-L31

import Mathlib
import Definitions.hex_5c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectionIsUnitOfCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing
open IsLocalRing

theorem GlobalTheory.preTilt_isLocalRing : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsLocalRing O]
    [Fact ¬IsUnit (p : O)], IsLocalRing (PreTilt O p) := by sorry
