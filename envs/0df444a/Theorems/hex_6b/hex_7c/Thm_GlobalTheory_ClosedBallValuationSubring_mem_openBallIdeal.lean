-- Prove2me | Theorems.hex_6b.hex_7c.Thm_GlobalTheory_ClosedBallValuationSubring_mem_openBallIdeal
-- name    : GlobalTheory.ClosedBallValuationSubring.mem_openBallIdeal
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:04:18.32541+00:00
-- url     : https://prove2.me/theorems/6b7c8222-2925-4c28-bb10-b1485da10ed0
-- title:
--   Closed Ball Valuation Subring: mem open Ball Ideal
-- statement:
--   The Closed Ball Valuation Subring construction uses the mem open Ball Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ClosedBallValuationSubringToSubring.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ClosedBallValuationSubringToSubring.lean#L54-L55

import Mathlib
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ClosedBallValuationSubring
variable (K : Type*) [NormedField K] [IsUltrametricDist K]
variable {K}

theorem GlobalTheory.ClosedBallValuationSubring.mem_openBallIdeal {x : closedBallSubring K} :
    x ∈ openBallIdeal K ↔ ‖(x : K)‖ < 1 := by sorry
