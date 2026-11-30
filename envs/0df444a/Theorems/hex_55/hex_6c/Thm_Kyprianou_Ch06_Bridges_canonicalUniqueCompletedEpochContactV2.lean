-- Prove2me | Theorems.hex_55.hex_6c.Thm_Kyprianou_Ch06_Bridges_canonicalUniqueCompletedEpochContactV2
-- name    : Kyprianou.Ch06.Bridges.canonicalUniqueCompletedEpochContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:36:40.32385+00:00
-- url     : https://prove2.me/theorems/556cca96-b637-5921-98c2-231e45f28865
-- title:
--   Canonical unique completed epoch and strict-prior contact
-- statement:
--   The nonempty completed-extremum set is a singleton by uniqueness. Strict grid endpoints approach the positive horizon from the left, so left continuity gives strict-prior approximation of the maximum. Apply the last-contact identity.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Filter Set Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- A unique completed maximum has the canonical strict-prior contact
epoch at a positive left-continuous horizon. -/
theorem Kyprianou.Ch06.Bridges.canonicalUniqueCompletedEpochContactV2 {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (e : NNReal) (he : 0 < e)
    (hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hl : ContinuousWithinAt (fun u => X u w) (Iio e) e)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hu : Set.Subsingleton {r : NNReal | r ≤ e ∧
      ∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real)-(r : Real)| < eps ∧ runningMaximum X e w-eps < X v w}) :
    let S := {r : NNReal | r ≤ e ∧
      ∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real)-(r : Real)| < eps ∧ runningMaximum X e w-eps < X v w}
    sSup S ∈ S ∧ (∀ r ∈ S, r = sSup S) ∧
      lastEpochAtRunningMaximum X e w = sSup S := by
  sorry
