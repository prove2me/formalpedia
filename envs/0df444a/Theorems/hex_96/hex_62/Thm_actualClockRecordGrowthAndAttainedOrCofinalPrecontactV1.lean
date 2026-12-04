-- Prove2me | Theorems.hex_96.hex_62.Thm_actualClockRecordGrowthAndAttainedOrCofinalPrecontactV1
-- name    : actualClockRecordGrowthAndAttainedOrCofinalPrecontactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:51:35.617225+00:00
-- url     : https://prove2.me/theorems/9662506a-837d-50a9-b8d2-cc300065fa28
-- title:
--   Actual regular and marked clocks give the required record and precontact geometry
-- statement:
--   On a regular path use immediate future maximum contacts at a strict record and cofinal previous contacts. With locally finite contacts, the positive marked clock atom and last finite preceding contact give the same admissible geometry.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Data.Finset.Max
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_e6.hex_54.Thm_strictClockPrelevelDetectsOpenMaximumContactsV1
import Theorems.hex_e7.hex_47.Thm_locallyFinitePositiveMaximumContactsHavePositiveClockAtomsV1
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology

theorem actualClockRecordGrowthAndAttainedOrCofinalPrecontactV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun u => L u w))
    (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hBranch :
      (∀ (t : NNReal), 0 < t → ∀ x : ℝ,
        (∀ r < t, runningMaximum X r w ≤ x) → x < runningMaximum X t w →
        ∀ u > t, ∃ v : NNReal, t < v ∧ v < u ∧ X v w = runningMaximum X v w) ∨
      (∀ t : NNReal, {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w}.Finite)) :
    (∀ (t : NNReal), 0 < t → ∀ x : ℝ,
      (∀ r < t, runningMaximum X r w ≤ x) → x < X t w →
      ∀ u > t, sSup ((fun a => L a w) '' Iio t) < L u w) ∧
    (∀ (t : NNReal), 0 < t →
      let g := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
      let s := sSup ((fun a => L a w) '' Iio t)
      g < t → 0 < g →
        (∃ r < s, inverseLocalTime L r w = (g:WithTop NNReal)) ∨
        (∀ b : ℝ, b < runningMaximum X g w →
          ∃ a < g, b < runningMaximum X a w)) := by sorry
