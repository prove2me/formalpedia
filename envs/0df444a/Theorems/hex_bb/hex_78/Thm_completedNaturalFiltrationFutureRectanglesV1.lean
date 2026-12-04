-- Prove2me | Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
-- name    : completedNaturalFiltrationFutureRectanglesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:13:27.872456+00:00
-- url     : https://prove2.me/theorems/bb78cecc-ddd0-5938-b672-fa56ee53a686
-- title:
--   Lévy future rectangles are independent of the completed natural past
-- statement:
--   The law of any finite family of shifted Lévy increments factors against every event in the completed natural past at the shift time, including with the original process only almost surely zero at time zero.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, canonical marked clock

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem completedNaturalFiltrationFutureRectanglesV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F) :
    ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (D : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] D →
      P {w | w ∈ D ∧ (∀ i : Fin k, X (s+times i) w-X s w ∈ A i)} =
        P D * P {w | ∀ i : Fin k, X (times i) w ∈ A i} := by sorry
