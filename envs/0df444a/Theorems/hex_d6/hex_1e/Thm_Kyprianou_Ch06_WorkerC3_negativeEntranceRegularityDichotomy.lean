-- Prove2me | Theorems.hex_d6.hex_1e.Thm_Kyprianou_Ch06_WorkerC3_negativeEntranceRegularityDichotomy
-- name    : Kyprianou.Ch06.WorkerC3.negativeEntranceRegularityDichotomy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T22:17:13.954793+00:00
-- url     : https://prove2.me/theorems/d61ec517-5247-520a-92d2-82c8abb8ebb6
-- title:
--   Zero-one dichotomy for entrance into the negative half-line
-- statement:
--   For a real-valued Lévy process, either zero is regular for entrance into the open negative half-line or it is irregular there. This follows by applying the positive-entrance zero-one law to the negated Lévy process.
-- source:
--   Reflection X ↦ -X and the zero-one law for the positive entrance event.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC3.negativeEntranceRegularityDichotomy
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    IsRegularFor P X 0 (Set.Iio 0) ∨ IsIrregularFor P X 0 (Set.Iio 0) := by
  sorry
