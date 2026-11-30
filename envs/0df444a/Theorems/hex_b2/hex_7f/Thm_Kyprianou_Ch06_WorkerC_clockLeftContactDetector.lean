-- Prove2me | Theorems.hex_b2.hex_7f.Thm_Kyprianou_Ch06_WorkerC_clockLeftContactDetector
-- name    : Kyprianou.Ch06.WorkerC.clockLeftContactDetector
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:02:30.573098+00:00
-- url     : https://prove2.me/theorems/b27f72bb-5770-518f-ae35-a065c1fafe0c
-- title:
--   An adapted left-support detector for maximum contacts
-- statement:
--   Given an adapted clock, there is a jointly measurable detector of maximum contact whose section at each deterministic time is measurable in the supplied filtration. On each continuous supported clock path and right-continuous underlying path bounded above on compact intervals, the detector disagrees with the maximum contact set only at countably many times.
-- source:
--   Kyprianou Chapter 6, contact support and occupation

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_c6.hex_02.Thm_Kyprianou_Ch06_WorkerC_maximumContactClosureDifferenceCountable
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The left support of a continuous clock is observable from its past.
It agrees with maximum contacts apart from a countable set of times. -/

theorem Kyprianou.Ch06.WorkerC.clockLeftContactDetector {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hL : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t)) :
    ∃ C : Set (NNReal × Omega), MeasurableSet C ∧
      (∀ t, @MeasurableSet Omega (F t) {w | (t,w) ∈ C}) ∧
      ∀ w, (∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) →
        (∀ t, BddAbove ((fun u => X u w) '' Icc 0 t)) →
        Continuous (fun t => L t w) → HasLocalTimeSupportAtMaximum X L w →
        (({t | (t,w) ∈ C} \ MaximumContactTimes X w) ∪
          (MaximumContactTimes X w \ {t | (t,w) ∈ C})).Countable := by
  sorry
