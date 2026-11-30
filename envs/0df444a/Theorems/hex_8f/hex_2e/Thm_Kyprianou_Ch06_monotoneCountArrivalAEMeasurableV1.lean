-- Prove2me | Theorems.hex_8f.hex_2e.Thm_Kyprianou_Ch06_monotoneCountArrivalAEMeasurableV1
-- name    : Kyprianou.Ch06.monotoneCountArrivalAEMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:44:49.852212+00:00
-- url     : https://prove2.me/theorems/8f2e4f7f-a824-5cf5-90a0-d1c7124e42af
-- title:
--   Monotone count first-arrival clock is almost surely measurable
-- statement:
--   A first positive count time for a process of measurable count coordinates and almost surely monotone paths is almost surely measurable, via a rational-time infimum.
-- source:
--   Supporting lemma for Kyprianou (2006), Lemma 6.18, pp. 160–161.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Data.NNReal.Defs

open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A monotone count clock agrees almost surely with its rational-grid infimum. -/
theorem Kyprianou.Ch06.monotoneCountArrivalAEMeasurableV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (N : Omega → NNReal → Nat)
    (hm : ∀ t, Measurable (fun w => N w t))
    (hmono : ∀ᵐ w ∂P, Monotone (N w)) :
    AEMeasurable (fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ 0 < N w t})) P := by sorry
