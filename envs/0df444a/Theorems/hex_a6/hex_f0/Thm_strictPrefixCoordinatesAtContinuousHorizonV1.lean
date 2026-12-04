-- Prove2me | Theorems.hex_a6.hex_f0.Thm_strictPrefixCoordinatesAtContinuousHorizonV1
-- name    : strictPrefixCoordinatesAtContinuousHorizonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:18:45.858288+00:00
-- url     : https://prove2.me/theorems/a6f0733b-433d-5d73-a332-c7d079dc759a
-- title:
--   Strict-prefix and canonical coordinates at a continuous horizon
-- statement:
--   At a positive horizon where the path is continuous from the left, the strict-prefix high equals the inclusive running maximum, the strict-prefix last contact equals the Chapter 6 canonical contact epoch, and the genuine left-limit value equals the current value.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem strictPrefixCoordinatesAtContinuousHorizonV1
    {Ω : Type} (X Xleft : NNReal → Ω → ℝ) (w : Ω)
    (t : NNReal) (ht : 0 < t)
    (hBd : BddAbove ((fun u => X u w) '' Icc 0 t))
    (hCont : ContinuousWithinAt (fun u => X u w) (Iio t) t)
    (hLeft : Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds (Xleft t w))) :
    sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w} = runningMaximum X t w ∧
    sSup {r : NNReal | r < t ∧ X r w = runningMaximum X r w} =
      lastEpochAtRunningMaximum X t w ∧ Xleft t w = X t w := by sorry
