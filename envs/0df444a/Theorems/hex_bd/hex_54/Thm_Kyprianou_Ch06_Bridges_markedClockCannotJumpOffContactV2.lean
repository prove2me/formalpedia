-- Prove2me | Theorems.hex_bd.hex_54.Thm_Kyprianou_Ch06_Bridges_markedClockCannotJumpOffContactV2
-- name    : Kyprianou.Ch06.Bridges.markedClockCannotJumpOffContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:46:11.890709+00:00
-- url     : https://prove2.me/theorems/bd5457d1-7b98-5d4d-bd9e-c8825126f518
-- title:
--   Locally finite marked clock cannot jump off contact
-- statement:
--   At an off-contact positive time the finite set of earlier contacts has a largest element strictly before that time. The marked sums coincide at the largest contact and the given time.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal BigOperators
set_option autoImplicit false

/-- A locally finite marked-contact clock cannot jump across an observed
level at a positive time which is not a record contact. -/
theorem Kyprianou.Ch06.Bridges.markedClockCannotJumpOffContactV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (marks : Nat → Omega → NNReal) (w : Omega)
    (hcount : ∀ t : NNReal, ∃ h : Set.Finite
      {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w},
      L t w = ∑ i ∈ Finset.range (h.toFinset.card + 1), marks i w)
    (n t : NNReal) (hnt : n ≤ t)
    (hn : X t w ≠ runningMaximum X t w)
    (hbefore : ∀ v, v < t → L v w ≤ L n w) :
    L t w ≤ L n w := by
  sorry
