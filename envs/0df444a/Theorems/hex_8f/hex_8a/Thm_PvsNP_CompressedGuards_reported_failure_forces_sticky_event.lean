-- Prove2me | Theorems.hex_8f.hex_8a.Thm_PvsNP_CompressedGuards_reported_failure_forces_sticky_event
-- name    : PvsNP.CompressedGuards.reported_failure_forces_sticky_event
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T04:02:36.055573+00:00
-- url     : https://prove2.me/theorems/8f8a29bf-d3ad-5c50-b12f-3454c32d0ef8
-- title:
--   Any predicted guard failure forces a common sticky event by the reported deadline
-- statement:
--   Consider a deterministic transition and proposed block boundaries with nondecreasing clock readings. The initial observation is correct. Whenever a boundary's observation agrees with the prediction and its guard passes, assume the actual transition iterated for the stated block duration reaches the next claimed boundary and validates its observation. Every failed guard forces the same sticky event within a fixed delay. If any reported index has a failed predicted guard and its clock plus the delay fits the deadline, prove that the actual execution has the sticky event by the deadline. This criterion can be used even when the reported index is later than the first failure.
-- source:
--   A certificate for a deadline-bounded emission, in the recorded native guarded-block analysis. Related scheduled output criterion https://prove2.me/theorems/9514f588-9b57-5c90-a274-c689edf97b4b .

import Mathlib

set_option autoImplicit false

theorem PvsNP.CompressedGuards.reported_failure_forces_sticky_event
    {C O : Type*} (step : C → C) (state : ℕ → C) (tick : ℕ → ℕ)
    (observe : C → ℕ → O) (predicted : ℕ → O) (guard : ℕ → O → Prop)
    (reportedEvent : C → Bool) (delay horizon reported : ℕ)
    (startTick : tick 0 = 0) (clockOrder : Monotone tick)
    (startObservation : observe (state 0) 0 = predicted 0)
    (passing : ∀ i, observe (state i) (tick i) = predicted i →
      guard i (observe (state i) (tick i)) →
      (step^[tick (i+1) - tick i]) (state i) = state (i+1) ∧
        observe (state (i+1)) (tick (i+1)) = predicted (i+1))
    (failing : ∀ i, ¬ guard i (observe (state i) (tick i)) →
      reportedEvent ((step^[delay]) (state i)) = true)
    (sticky : ∀ c, reportedEvent c = true → reportedEvent (step c) = true)
    (violation : ¬ guard reported (predicted reported))
    (within : tick reported + delay ≤ horizon) :
    reportedEvent ((step^[horizon]) (state 0)) = true := by sorry
