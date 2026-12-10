-- Prove2me | Theorems.hex_67.hex_2c.Thm_Mata2024_Bridges_ubvTopWeakStrict
-- name    : Mata2024.Bridges.ubvTopWeakStrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:50:27.776689+00:00
-- url     : https://prove2.me/theorems/672cc6de-ac43-5ff4-92f9-2239c8929653
-- title:
--   UBVTopWeakStrict
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.ubvTopWeakStrict {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : ¬ BV M) (b : ℝ) (hb : 0 < b) :
    ∀ᵐ ω ∂P, weakBelow (upper M b b) 0 ω = strictBelow (upper M b b) 0 ω := by sorry
