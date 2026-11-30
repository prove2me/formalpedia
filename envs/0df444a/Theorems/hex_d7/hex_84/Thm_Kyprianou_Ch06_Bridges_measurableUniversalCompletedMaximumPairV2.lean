-- Prove2me | Theorems.hex_d7.hex_84.Thm_Kyprianou_Ch06_Bridges_measurableUniversalCompletedMaximumPairV2
-- name    : Kyprianou.Ch06.Bridges.measurableUniversalCompletedMaximumPairV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:30:27.138248+00:00
-- url     : https://prove2.me/theorems/d784b051-17b9-52de-a280-9916e4e544d2
-- title:
--   Universal measurable completed maximum epoch and height functional
-- statement:
--   There is a single measurable functional of horizon and coordinate path which returns the completed maximum epoch and height for every right-continuous compact-bounded real path starting at zero. It includes left-limit maxima by taking the limit of last near-maximum threshold epochs.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_2d.hex_0b.Thm_Kyprianou_Ch06_Bridges_completedEpochNearMaximumThresholdsV2
import Theorems.hex_c6.hex_6d.Thm_Kyprianou_Ch06_Bridges_nearMaximumEpochDenseObservationsV2
import Mathlib
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.measurableUniversalCompletedMaximumPairV2 :
    ∃ J : NNReal × (NNReal → Real) → NNReal × Real, Measurable J ∧
      ∀ (f : NNReal → Real), f 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, BddAbove (f '' Icc 0 t)) → ∀ t : NNReal,
      let H := sSup (f '' Icc 0 t)
      J (t,f) = (sSup {r : NNReal | r ≤ t ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ t ∧
          |(u:Real)-(r:Real)| < eps ∧ H-eps < f u},H) := by
  sorry
