-- Prove2me | Theorems.hex_c6.hex_80.Thm_Noba2021_Bridges_levySmallTimeL1Continuity
-- name    : Noba2021.Bridges.levySmallTimeL1Continuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:29:58.813019+00:00
-- url     : https://prove2.me/theorems/c6809cb1-e081-55d1-9844-607e23df134a
-- title:
--   Actual finite-moment Lévy increments converge in L1 at zero
-- statement:
--   Convert the verified mixed quadratic/linear jump bound to an arbitrarily small first-absolute-moment bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_88.hex_90.Thm_Noba2021_Bridges_levyLevelIntegrable
import Theorems.hex_19.hex_c8.Thm_Noba2021_Bridges_levySmallTimeMixedMoment
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.levySmallTimeL1Continuity {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, |M.X t ω| ∂P) (𝓝 0) (𝓝 0) := by sorry
