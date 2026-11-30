-- Prove2me | Theorems.hex_69.hex_fc.Thm_Kyprianou_Ch06_Bridges_uniqueCompletedMaximiserEqualsLastContactV2
-- name    : Kyprianou.Ch06.Bridges.uniqueCompletedMaximiserEqualsLastContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:01:41.336463+00:00
-- url     : https://prove2.me/theorems/69fc3e46-631a-533d-ab67-f61992bafe00
-- title:
--   Unique completed maximum equals the last strict-prior contact
-- statement:
--   A unique completed maximum epoch is the supremum of strict-prior maximum contacts when the maximum can be approached before the horizon. No later contact is possible since it would attain the same maximum. If all contacts end earlier then the proved no-contact baseline bound forces an earlier completed maximiser.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- If a completed maximum epoch is unique and the terminal maximum is
approachable strictly before the horizon, it equals the last contact epoch. -/
theorem Kyprianou.Ch06.Bridges.uniqueCompletedMaximiserEqualsLastContactV2 {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (e g : NNReal)
    (hRC : ∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r)
    (hb : ∀ r, BddAbove ((fun u : NNReal => X u w) '' Icc 0 r))
    (hge : g ≤ e)
    (hg : ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
      |(u : Real) - (g : Real)| < eps ∧ runningMaximum X e w - eps < X u w)
    (huniq : ∀ r : NNReal, r ≤ e →
      (∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
        |(u : Real) - (r : Real)| < eps ∧ runningMaximum X e w - eps < X u w) → r = g)
    (hprior : ∀ eps : Real, 0 < eps → ∃ u : NNReal, u < e ∧
      runningMaximum X e w - eps < X u w) :
    lastEpochAtRunningMaximum X e w = g := by
  sorry
