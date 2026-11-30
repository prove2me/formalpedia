-- Prove2me | Theorems.hex_7b.hex_d3.Thm_GlobalTheory_NilpotentOfTracePowers_isNilpotent_of_trace_pow
-- name    : GlobalTheory.NilpotentOfTracePowers.isNilpotent_of_trace_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:23:26.130306+00:00
-- url     : https://prove2.me/theorems/7bd3fae1-7b0d-4889-8786-26f4602a2fd8
-- title:
--   Nilpotent Of Trace Powers: is Nilpotent of trace pow
-- statement:
--   The Nilpotent Of Trace Powers construction uses the is Nilpotent of trace pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNilpotentOfTracePow.lean#L40-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNilpotentOfTracePow.lean#L40-L71

import Mathlib
import Definitions.hex_f4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNilpotentOfTracePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NilpotentOfTracePowers

theorem GlobalTheory.NilpotentOfTracePowers.isNilpotent_of_trace_pow {K : Type} [Field K] [CharZero K] {V : Type} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V)
    (h : ∀ k : ℕ, 1 ≤ k → LinearMap.trace K V (f ^ k) = 0) : IsNilpotent f := by sorry
