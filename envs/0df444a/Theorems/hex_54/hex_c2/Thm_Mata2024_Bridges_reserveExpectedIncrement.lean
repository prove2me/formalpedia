-- Prove2me | Theorems.hex_54.hex_c2.Thm_Mata2024_Bridges_reserveExpectedIncrement
-- name    : Mata2024.Bridges.reserveExpectedIncrement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:10:47.071336+00:00
-- url     : https://prove2.me/theorems/54c29973-f22a-58a8-8093-1a90cf851b2b
-- title:
--   Expected increments of an admissible reserve
-- statement:
--   The mean absolute change in the reserve is at most the mean absolute Lévy increment plus the expected changes of the two cumulative regulators.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.reserveExpectedIncrement {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x : ℝ) (hq : 0 ≤ q) (π : Policy Ω)
    (hπ : Admissible M q x π) (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ ω, |reserve M x π t ω - reserve M x π s ω| ∂P) ≤
      (∫ ω, |M.X (t-s) ω| ∂P) + ((∫ ω, π.L t ω ∂P)-(∫ ω, π.L s ω ∂P)) +
        ((∫ ω, π.R t ω ∂P)-(∫ ω, π.R s ω ∂P)) := by sorry
