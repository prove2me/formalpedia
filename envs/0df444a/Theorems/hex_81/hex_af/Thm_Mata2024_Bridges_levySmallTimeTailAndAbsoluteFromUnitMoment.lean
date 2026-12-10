-- Prove2me | Theorems.hex_81.hex_af.Thm_Mata2024_Bridges_levySmallTimeTailAndAbsoluteFromUnitMoment
-- name    : Mata2024.Bridges.levySmallTimeTailAndAbsoluteFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:01:32.189184+00:00
-- url     : https://prove2.me/theorems/81af9b81-a91a-5206-8963-f6a4841ef4c5
-- title:
--   LevySmallTimeTailAndAbsoluteFromUnitMoment
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.levySmallTimeTailAndAbsoluteFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F) (hM : Integrable (M.X 1) P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      (∀ r > (0:ℝ), ∀ t : ℝ≥0, t≤1 →
        P {ω | r≤|M.X t ω|} ≤ (t:ℝ≥0∞)*(C/ENNReal.ofReal (min (r^2) r))) ∧
      (∀ t : ℝ≥0, 0<t → t≤1 → ∀ u≤t,
        (∫⁻ ω, ENNReal.ofReal |M.X u ω| ∂P) ≤
          ENNReal.ofReal (Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C.toReal*(t:ℝ))) := by sorry
