-- Prove2me | Theorems.hex_4a.hex_f9.Thm_Kyprianou_Ch06_maximumClockPlateauEquivalence
-- name    : Kyprianou.Ch06.maximumClockPlateauEquivalence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:46:03.037188+00:00
-- url     : https://prove2.me/theorems/4af9bf16-86a1-5509-9453-44bf804f1410
-- title:
--   Continuous maximum clock and running maximum have equal plateau intervals
-- statement:
--   For continuous increasing local time with maximum support, a continuous running maximum, and immediate upward restarts at rational inverse epochs, the constant intervals of the maximum and clock coincide.
-- source:
--   Kyprianou (2006), Exercise 6.6; local-time support and regeneration.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem maximumClockPlateauEquivalence {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (hM : Continuous (fun t => runningMaximum X t w))
    (hsupp : HasLocalTimeSupportAtMaximum X L w)
    (hInv : ∀ q : ℚ, let s := Real.toNNReal (q:ℝ)
      inverseLocalTime L s w ≠ ⊤ →
      let u := (inverseLocalTime L s w).untopD 0
      X u w = runningMaximum X u w ∧
        ∀ eps : NNReal, 0 < eps → ∃ r : NNReal, r < eps ∧ X u w < X (u+r) w) :
    ∀ a b : NNReal, a ≤ b →
      (L a w = L b w ↔ runningMaximum X a w = runningMaximum X b w) := by
  sorry
end Kyprianou.Ch06
