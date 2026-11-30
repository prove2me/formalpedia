-- Prove2me | Theorems.hex_d7.hex_cc.Thm_Kyprianou_Ch06_WorkerC_continuousInverseOccupationSlopeAtAELevels
-- name    : Kyprianou.Ch06.WorkerC.continuousInverseOccupationSlopeAtAELevels
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:44:03.696356+00:00
-- url     : https://prove2.me/theorems/d7cc2d7d-63e1-5380-95d5-89606299c93c
-- title:
--   Pathwise inverse occupation derivative at almost every surviving level
-- statement:
--   For a continuous maximum-supported clock with proportional contact occupation, its chronological inverse has right derivative equal to the occupation coefficient at Lebesgue almost every interior level of any surviving bounded interval.
-- source:
--   Kyprianou Chapter 6 Corollary 6.11

import Theorems.hex_e9.hex_42.Thm_Kyprianou_Ch06_WorkerC_noncontactClockImageCountable
import Theorems.hex_a2.hex_d4.Thm_Kyprianou_Ch06_WorkerC_continuousClockInverseInterval
import Theorems.hex_ce.hex_50.Thm_Kyprianou_Ch06_WorkerC_inverseClockSingularRemainder
import Theorems.hex_1f.hex_6d.Thm_Kyprianou_Ch06_WorkerC_inverseSlopeFromSingularRemainder
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- On every surviving bounded level interval, the pathwise right
inverse derivative is the contact occupation coefficient almost everywhere. -/

theorem Kyprianou.Ch06.WorkerC.continuousInverseOccupationSlopeAtAELevels {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (a H : NNReal)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hC : MeasurableSet (MaximumContactTimes X w))
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (hs : HasLocalTimeSupportAtMaximum X L w)
    (hfin : inverseLocalTime L H w ≠ ⊤)
    (hOcc : ∀ t : NNReal,
      (∫ u in Icc (0 : NNReal) t,
        if X u w = runningMaximum X u w then (1 : Real) else 0
          ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))) =
        (a : Real)*(L t w : Real)) :
    ∀ᵐ x ∂(volume : Measure Real), 0 < x → x < (H : Real) →
      Tendsto (fun h : Real =>
        ((((inverseLocalTime L (x+h).toNNReal w).untopD 0 : NNReal) : Real) -
          (((inverseLocalTime L x.toNNReal w).untopD 0 : NNReal) : Real))/h)
        (nhdsWithin 0 (Ioi 0)) (nhds (a : Real)) := by
  sorry
