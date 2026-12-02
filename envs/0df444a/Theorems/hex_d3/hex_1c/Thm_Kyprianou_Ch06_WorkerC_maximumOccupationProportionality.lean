-- Prove2me | Theorems.hex_d3.hex_1c.Thm_Kyprianou_Ch06_WorkerC_maximumOccupationProportionality
-- name    : Kyprianou.Ch06.WorkerC.maximumOccupationProportionality
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:23:38.100129+00:00
-- url     : https://prove2.me/theorems/d31cb5ae-0f47-5712-ab06-c0b15730d615
-- title:
--   Occupation at the running maximum is proportional to continuous local time
-- statement:
--   For a real Levy process regular for the closed nonnegative half-line and any continuous local time at the maximum, there exists a nonnegative coefficient expressing ordinary occupation at the running maximum as that coefficient times local time, simultaneously for all times almost surely.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.maximumOccupationProportionality
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hClosedRegular : IsRegularFor P X 0 (Set.Ici 0))
    (hL : IsContinuousLocalTimeAtMaximum P F X L) :
    ∃ a : NNReal,
      (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) := by
  sorry
