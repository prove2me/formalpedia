-- Prove2me | Theorems.hex_ba.hex_c7.Thm_Kyprianou_Ch03_levy_coordinate_measurable
-- name    : Kyprianou.Ch03.levy_coordinate_measurable
-- status  : Disproved
-- author  : @pageman
-- created : 2026-11-28T10:02:35.810889+00:00
-- url     : https://prove2.me/theorems/bac71097-0343-4c83-bfd6-6fe3a2804b14
-- title:
--   Lévy process coordinates are measurable
-- statement:
--   For a Lévy process $X$ under a probability $P$, each coordinate map $\omega\mapsto X_t(\omega)$ is measurable.
--
--   **Formalization Note.** Bridge from the Lévy predicate to pointwise measurability used by Blumenthal increment maps.
-- source:
--   Kyprianou Ch.3; Blumenthal measurability leaf

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

namespace Kyprianou.Ch03

/-- Coordinate maps of a Lévy process are measurable. Bridge axiom from path regularity /
canonical realization into pointwise measurability (needed by Blumenthal increments). -/
theorem levy_coordinate_measurable
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (t : NNReal) :
    Measurable (X t) := by
  sorry

end Kyprianou.Ch03
