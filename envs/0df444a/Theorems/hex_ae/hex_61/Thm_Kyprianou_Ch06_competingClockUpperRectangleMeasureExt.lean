-- Prove2me | Theorems.hex_ae.hex_61.Thm_Kyprianou_Ch06_competingClockUpperRectangleMeasureExt
-- name    : Kyprianou.Ch06.competingClockUpperRectangleMeasureExt
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T12:04:51.357798+00:00
-- url     : https://prove2.me/theorems/ae616f8b-d02b-499d-89df-f593ae46fdde
-- title:
--   Finite measure uniqueness on upper rectangles of competing clocks
-- statement:
--   The upper rays and the whole space form a generating pi-system. Their rectangles determine finite measures on the pair of extended nonnegative clocks, allowing the winning event to be evaluated from joint survival laws.
-- source:
--   Kyprianou (2006), Lemma 6.18, supporting measure-theoretic reduction.

import Mathlib
open MeasureTheory Set MeasurableSpace
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.competingClockUpperRectangleMeasureExt
    (mu nu : Measure (WithTop NNReal × WithTop NNReal))
    [IsFiniteMeasure mu]
    (h : ∀ S T : Set (WithTop NNReal),
      (S = univ ∨ ∃ s : WithTop NNReal, S = Ioi s) →
      (T = univ ∨ ∃ t : WithTop NNReal, T = Ioi t) →
      mu (S ×ˢ T) = nu (S ×ˢ T)) :
    mu = nu := by sorry
