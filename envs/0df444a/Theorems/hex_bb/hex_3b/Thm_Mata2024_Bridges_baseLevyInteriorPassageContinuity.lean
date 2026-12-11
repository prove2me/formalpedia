-- Prove2me | Theorems.hex_bb.hex_3b.Thm_Mata2024_Bridges_baseLevyInteriorPassageContinuity
-- name    : Mata2024.Bridges.baseLevyInteriorPassageContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:42:47.862475+00:00
-- url     : https://prove2.me/theorems/bb3ba6e2-a9f0-531c-bd5b-d5b559c320ee
-- title:
--   BaseLevyInteriorPassageContinuity
-- statement:
--   The upper and lower first passage clocks are almost surely continuous at a fixed interior start.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.baseLevyInteriorPassageContinuity {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b x : ℝ) (hx : x∈Ioo 0 b) :
    let U (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstAbove (fun t w => y+M.X t w) b ω
    let D (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstBelow (fun t w => y+M.X t w) 0 ω
    ∀ᵐ ω ∂P, ContinuousAt (fun y => U y ω) x ∧ ContinuousAt (fun y => D y ω) x := by sorry
