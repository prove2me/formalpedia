-- Prove2me | Theorems.hex_8a.hex_93.Thm_actualLadderLeftCoordinatesAtNewChronologicalRecordV1
-- name    : actualLadderLeftCoordinatesAtNewChronologicalRecordV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:00:56.173527+00:00
-- url     : https://prove2.me/theorems/8a93055e-09a5-5b47-8a1b-bbb982d8c522
-- title:
--   At a strict chronological record the actual inverse ladder left coordinates are exact
-- statement:
--   At a strict record, a first strict inverse sample at its chronological prelevel has inverse left time equal to the last maximum contact and left height equal to the strict prefix maximum.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_e6.hex_54.Thm_strictClockPrelevelDetectsOpenMaximumContactsV1
import Theorems.hex_7e.hex_d1.Thm_intermediateLevelFirstStrictPassageIsMaximumContactV1
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology

theorem actualLadderLeftCoordinatesAtNewChronologicalRecordV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (s t : NNReal) (hs : 0 < s) (ht : 0 < t)
    (hX0 : X 0 w = 0)
    (hR : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun u => L u w)) (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hLabel : s = sSup ((fun u => L u w) '' Iio t))
    (hEarlier : ∀ r < s, inverseLocalTime L r w < (t:WithTop NNReal)) :
    let g := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
    (g < t → 0 < g →
      (∃ r < s, inverseLocalTime L r w = (g:WithTop NNReal)) ∨
        (∀ b : ℝ, b < runningMaximum X g w →
          ∃ a < g, b < runningMaximum X a w)) →
    inverseLocalTimeLeft L s w = (g:WithTop NNReal) ∧
    sSup {y : ℝ | ∃ r < s,
      y = runningMaximum X ((inverseLocalTime L r w).untopD 0) w} =
      sSup {y : ℝ | ∃ a < t, y = X a w} := by sorry
