-- Prove2me | Theorems.hex_d8.hex_c2.Thm_GlobalTheory_trace_eq_zero_of_coord_move
-- name    : GlobalTheory.trace_eq_zero_of_coord_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:42:20.048827+00:00
-- url     : https://prove2.me/theorems/d8c2629d-453d-5825-9bb3-67a0b5dbf6ca
-- title:
--   Global Theory: trace eq zero of coord move
-- statement:
--   The Global Theory construction uses the trace eq zero of coord move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinrankEqCardMulAndTraceEqZeroOfFreeValues.lean#L5-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinrankEqCardMulAndTraceEqZeroOfFreeValues.lean#L5-L15

import Mathlib
import Definitions.hex_0c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.trace_eq_zero_of_coord_move {X W : Type} [Fintype X] [DecidableEq X] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (π : X → X) (hπ : ∀ c, π c ≠ c)
    (φ : X → Module.End ℂ W) (M : Module.End ℂ (X → W)) (hM : ∀ f c, M f c = φ c (f (π c))) :
    LinearMap.trace ℂ (X → W) M = 0 := by sorry
