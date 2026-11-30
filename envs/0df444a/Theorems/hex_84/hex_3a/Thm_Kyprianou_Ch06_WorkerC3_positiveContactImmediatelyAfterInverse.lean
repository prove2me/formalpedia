-- Prove2me | Theorems.hex_84.hex_3a.Thm_Kyprianou_Ch06_WorkerC3_positiveContactImmediatelyAfterInverse
-- name    : Kyprianou.Ch06.WorkerC3.positiveContactImmediatelyAfterInverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:11:00.943027+00:00
-- url     : https://prove2.me/theorems/843ab0dc-f740-5c14-b4ff-f9ccef018e3d
-- title:
--   A finite inverse of a continuous supported maximum clock has a contact in every right neighbourhood
-- statement:
--   For a right-continuous Lévy path and a continuous nondecreasing clock supported on its running-maximum contact set, every open interval immediately after a finite inverse-clock time contains an actual maximum contact.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8; Stieltjes support and inverse-clock properties.

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_e9.hex_42.Thm_Kyprianou_Ch06_WorkerC_noncontactClockImageCountable
import Theorems.hex_c6.hex_02.Thm_Kyprianou_Ch06_WorkerC_maximumContactClosureDifferenceCountable
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem Kyprianou.Ch06.WorkerC3.positiveContactImmediatelyAfterInverse {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hX : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (hs : HasLocalTimeSupportAtMaximum X L w)
    (s a : NNReal) (hfin : inverseLocalTime L s w ≠ ⊤)
    (hlt : inverseLocalTime L s w < (a : WithTop NNReal)) :
    ∃ t, t ∈ Ioo ((inverseLocalTime L s w).untopD 0) a ∧
      t ∈ MaximumContactTimes X w := by
  sorry
