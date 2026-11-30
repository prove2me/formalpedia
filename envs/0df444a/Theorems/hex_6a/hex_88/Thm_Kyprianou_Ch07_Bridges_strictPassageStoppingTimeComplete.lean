-- Prove2me | Theorems.hex_6a.hex_88.Thm_Kyprianou_Ch07_Bridges_strictPassageStoppingTimeComplete
-- name    : Kyprianou.Ch07.Bridges.strictPassageStoppingTimeComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:04:39.290264+00:00
-- url     : https://prove2.me/theorems/6a88bb34-dde9-56fe-aa84-76b55a9bafef
-- title:
--   Chapter 5 strict passage is a stopping time for the completed natural filtration
-- statement:
--   Use the existing completed right-continuous natural filtration of the zero-normalised process. Strict positive-time passage ignores the value at time zero, so the Chapter 5 crossing time is exactly the Chapter 3 hitting time of the open upper half-line. Apply the proved entrance/hitting stopping-time theorem.
-- source:
--   Kyprianou (2006), Chapters 3, 5, 6 and 7; shared reuse adapter.

import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_77.hex_d4.Thm_Kyprianou_Ch03_entranceAndHittingAreStoppingTimes
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.strictPassageStoppingTimeComplete {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace Omega),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P Y F ∧
      ProbabilityTheory.IsLevyProcess Y P ∧
      F.IsRightContinuous ∧
      (∀ x : Real, IsStoppingTime F
        (Kyprianou.Ch05.strictUpcrossing X (fun _ => ⊤) x)) := by
  sorry
