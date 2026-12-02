-- Prove2me | Theorems.hex_74.hex_de.Thm_Kyprianou_Ch06_WorkerC_irregularNegativeOccupationProportionality
-- name    : Kyprianou.Ch06.WorkerC.irregularNegativeOccupationProportionality
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:08:50.814385+00:00
-- url     : https://prove2.me/theorems/74de01b7-67df-5565-b6a6-47d7cc215ce5
-- title:
--   Occupation proportionality for a continuous maximum clock when zero is irregular below
-- statement:
--   Under closed upper regularity and open lower irregularity, occupation at the running maximum is a deterministic multiple of any admissible continuous maximum local time.
-- source:
--   Kyprianou (2006), Theorem 6.8, positive occupation case.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.irregularNegativeOccupationProportionality
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hClosedRegular : IsRegularFor P X 0 (Set.Ici 0))
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0)) :
    ∃ a : NNReal,
      (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) := by
  sorry
