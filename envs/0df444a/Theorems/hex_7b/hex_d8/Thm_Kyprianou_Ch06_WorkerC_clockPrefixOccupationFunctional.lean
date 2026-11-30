-- Prove2me | Theorems.hex_7b.hex_d8.Thm_Kyprianou_Ch06_WorkerC_clockPrefixOccupationFunctional
-- name    : Kyprianou.Ch06.WorkerC.clockPrefixOccupationFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:11:37.316098+00:00
-- url     : https://prove2.me/theorems/7bd875ae-b776-5c99-8ed9-757f4372a142
-- title:
--   Nonatomic maximum-contact occupation is a measurable functional of the clock prefix
-- statement:
--   For any sigma-finite nonatomic measure on chronological time, the measure of maximum-contact times up to a deterministic horizon is a measurable function of the local-time clock prefix alone, for right-continuous paths bounded on compact intervals and clocks with the required support.
-- source:
--   Kyprianou (2006), Chapter 6, occupation and local time.

import Theorems.hex_c6.hex_02.Thm_Kyprianou_Ch06_WorkerC_maximumContactClosureDifferenceCountable
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Nonatomic maximum-contact occupation up to a deterministic horizon
is a measurable functional of the clock prefix alone. -/

theorem Kyprianou.Ch06.WorkerC.clockPrefixOccupationFunctional (mu : Measure NNReal) [SFinite mu] [NullSingletonClass mu]
    (t : NNReal) :
    ∃ G : (Iic t → NNReal) → ENNReal, Measurable G ∧
      ∀ {Omega : Type} (X : NNReal → Omega → Real)
        (L : NNReal → Omega → NNReal) (w : Omega),
        (∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r) →
        (∀ r, BddAbove ((fun u => X u w) '' Icc 0 r)) →
        HasLocalTimeSupportAtMaximum X L w →
        G (fun u => L u.val w) = mu (MaximumContactTimes X w ∩ Icc 0 t) := by
  sorry
