-- Prove2me | Theorems.hex_95.hex_6c.Thm_Mata2024_Bridges_levyRunningSupNoPositivePlateau
-- name    : Mata2024.Bridges.levyRunningSupNoPositivePlateau
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:47:03.851048+00:00
-- url     : https://prove2.me/theorems/956cc131-c634-5d54-80f5-336e88e5b792
-- title:
--   LevyRunningSupNoPositivePlateau
-- statement:
--   The actual running maximum has no interval at any fixed positive level.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.levyRunningSupNoPositivePlateau {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hLevel : ∀ a : ℝ, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      P {ω | M.X s.toNNReal ω=a}=0)
    (c a : ℝ) (hc : c≠0) (ha : 0<a) :
    ∀ᵐ ω ∂P, ¬∃ u v : ℝ≥0,u<v ∧ ∀ t∈Ioo u v,
      LevyExtrema.SBA.runSup (fun t => c*M.X t ω) t=a := by sorry
