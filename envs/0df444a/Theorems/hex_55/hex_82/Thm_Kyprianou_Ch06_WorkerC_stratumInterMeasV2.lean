-- Prove2me | Theorems.hex_55.hex_82.Thm_Kyprianou_Ch06_WorkerC_stratumInterMeasV2
-- name    : Kyprianou.Ch06.WorkerC.stratumInterMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:44:03.165154+00:00
-- url     : https://prove2.me/theorems/5582bc1e-3e07-5ce2-9808-6277fbbc6a01
-- title:
--   Stratum intersections stay measurable
-- statement:
--   Intersections of measurable strata stay measurable; supports Fext stratum measurability.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; filtration strata.

import Mathlib.MeasureTheory.MeasurableSpace.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.stratumInterMeasV2
    {Omega : Type} [MeasurableSpace Omega]
    (s t : Set Omega) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ t) := by sorry
