-- Prove2me | Theorems.hex_82.hex_5c.Thm_Kyprianou_Ch06_WorkerC1_realLevyOfEqualRawPathLaw
-- name    : Kyprianou.Ch06.WorkerC1.realLevyOfEqualRawPathLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:09:48.18146+00:00
-- url     : https://prove2.me/theorems/825c2b2a-027a-57ab-ad9e-7db67ab36379
-- title:
--   Transfer exact real Lévy process law under equal raw path measures
-- statement:
--   A coordinatewise measurable process with almost surely cadlag paths is a real Lévy process if its raw coordinate path measure equals that of a real Lévy process, on possibly different measure spaces.
-- source:
--   Chapter 6 stopped path law and coordinate transfer.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.realLevyOfEqualRawPathLaw
    {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) (Q : Measure Xi)
    (X : NNReal → Omega → Real) (Y : NNReal → Xi → Real)
    (hX : IsRealLevyProcess P X)
    (hYm : ∀ t, Measurable (Y t))
    (hYpath : ∀ᵐ w ∂Q, ∀ t : NNReal,
      ContinuousWithinAt (fun u => Y u w) (Ici t) t ∧
      (t = 0 ∨ ∃ x : Real, Tendsto (fun u => Y u w) (nhdsWithin t (Iio t)) (nhds x)))
    (hLaw : Measure.map (fun w t => Y t w) Q = Measure.map (fun w t => X t w) P) :
    IsRealLevyProcess Q Y := by
  sorry
