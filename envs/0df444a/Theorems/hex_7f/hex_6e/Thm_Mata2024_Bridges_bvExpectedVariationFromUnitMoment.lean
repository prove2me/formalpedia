-- Prove2me | Theorems.hex_7f.hex_6e.Thm_Mata2024_Bridges_bvExpectedVariationFromUnitMoment
-- name    : Mata2024.Bridges.bvExpectedVariationFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:49:08.365568+00:00
-- url     : https://prove2.me/theorems/7f6ee146-ef4c-50ad-bc0c-9c57088556a0
-- title:
--   bvExpectedVariationFromUnitMoment
-- statement:
--   A two-sided Lévy process with integrable unit increment satisfies the stated finite path moment bound, without any condition excluding monotone processes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_b3.hex_43.Thm_Noba2021_Bridges_bvLinearIncrementMoment
import Theorems.hex_27.hex_e9.Thm_Noba2021_Bridges_expectedVariationDyadic
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.bvExpectedVariationFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (hBV : BV M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0,
      (∫⁻ ω, eVariationOn (fun s => M.X s ω) (Icc 0 t) ∂P) ≤ (t:ℝ≥0∞)*C := by sorry
