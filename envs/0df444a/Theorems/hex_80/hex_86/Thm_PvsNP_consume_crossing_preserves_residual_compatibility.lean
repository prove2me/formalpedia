-- Prove2me | Theorems.hex_80.hex_86.Thm_PvsNP_consume_crossing_preserves_residual_compatibility
-- name    : PvsNP.consume_crossing_preserves_residual_compatibility
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T04:29:36.403774+00:00
-- url     : https://prove2.me/theorems/808692bc-a811-5f12-b98a-ed3c9d4349a9
-- title:
--   Consuming a matched crossing preserves the residual records at all three seams
-- statement:
--   A work cell keeps a list of remaining visits. A visit has an optional arrival and an optional departure, each carrying a side and a control state. The projection on a chosen side first lists arrivals across that side, in their crossing direction, then departures across that side. Consider a visit that is already active and departs toward a neighboring cell. Assume the two cells' residual projections on their shared seam are equal, and that the next visit of the destination is entered from that seam. Show that its entry has the control of the crossing. Remove the active visit and remove only the arrival of the destination visit. The shared residual projections remain equal, the projections on the two outer seams are preserved, and the total number of remaining visits decreases by one.
-- source:
--   Residual compatibility invariant in the compressed local crossing certificate. It is independent of how the visit lists are represented.

import Mathlib

set_option autoImplicit false

theorem PvsNP.consume_crossing_preserves_residual_compatibility
    {Control : Type*} (side : Bool) (control : Control)
    (active : Option (Bool × Control) × Option (Bool × Control))
    (rest destination : List (Option (Bool × Control) × Option (Bool × Control)))
    (alreadyArrived : active.1 = none) (departure : active.2 = some (side, control)) :
    let edge := fun (dir : Bool) (visits : List (Option (Bool × Control) × Option (Bool × Control))) =>
      visits.flatMap fun v =>
        (v.1.toList.filterMap fun incoming =>
          if incoming.1 = dir then some (!dir, incoming.2) else none) ++
          (v.2.toList.filter fun outgoing => outgoing.1 = dir)
    edge side (active :: rest) = edge (!side) destination →
    (∀ first later, destination = first :: later → ∃ q, first.1 = some (!side, q)) →
    ∃ first later, destination = first :: later ∧ first.1 = some (!side, control) ∧
      edge side rest = edge (!side) ((none, first.2) :: later) ∧
      edge (!side) rest = edge (!side) (active :: rest) ∧
      edge side ((none, first.2) :: later) = edge side destination ∧
      rest.length + ((none, first.2) :: later).length + 1 =
        (active :: rest).length + destination.length := by sorry
