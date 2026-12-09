-- Prove2me | Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
-- name    : Noba2021.Bridges.ubvStrictPassageZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:07:42.912293+00:00
-- url     : https://prove2.me/theorems/a51b47a9-c011-51e1-afae-9eb5c07bb415
-- title:
--   Both strict passages start immediately in unbounded variation
-- statement:
--   Transfer the regularity of each half-line to the almost-sure true Lévy paths.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_c7.hex_58.Thm_Noba2021_Bridges_ubvRegularAtBothSides
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.ubvStrictPassageZero {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ¬ BV M) : ∀ᵐ ω ∂P, firstAbove M.X 0 ω = 0 ∧ firstBelow M.X 0 ω = 0 := by sorry
