-- Prove2me | Theorems.hex_9d.hex_58.Thm_GlobalTheory_K5_completed_laurent_isDVR
-- name    : GlobalTheory.K5.completed_laurent_isDVR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:15:12.650962+00:00
-- url     : https://prove2.me/theorems/9d582237-45f8-51f1-86e7-2c4d3962c688
-- title:
--   K5: completed laurent is DVR
-- statement:
--   The K5 construction uses the completed laurent is DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompletedLaurentIsDVRStatement.lean#L75-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompletedLaurentIsDVRStatement.lean#L75-L86

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletedLaurentQuotPrimeEquivLaurentFp
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.completed_laurent_isDVR (p : ℕ) [Fact p.Prime] :
    ∃ _ : IsDomain (O0 p), IsDiscreteValuationRing (O0 p) ∧ Irreducible (p : O0 p) := by sorry
