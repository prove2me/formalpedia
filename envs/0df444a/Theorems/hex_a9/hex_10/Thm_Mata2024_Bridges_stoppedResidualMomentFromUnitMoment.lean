-- Prove2me | Theorems.hex_a9.hex_10.Thm_Mata2024_Bridges_stoppedResidualMomentFromUnitMoment
-- name    : Mata2024.Bridges.stoppedResidualMomentFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:56:45.43018+00:00
-- url     : https://prove2.me/theorems/a910c18c-8cff-5d4a-8a01-587cc4c26444
-- title:
--   StoppedResidualMomentFromUnitMoment
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedResidualMomentFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F) (hM : Integrable (M.X 1) P)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (r : ℝ) (hr : 0 < r)
    (hContact : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → r≤|M.X s ω|) :
    ∃ B C : ℝ≥0∞, B < ⊤ ∧ C < ⊤ ∧
      ∀ t : ℝ≥0, 0<t → t≤1 →
        (∫⁻ ω in {ω | τ ω < (t:WithTop ℝ≥0)},
          ENNReal.ofReal |M.X t ω-M.X ((τ ω).untopD 0) ω| ∂P) ≤
          (t:ℝ≥0∞)*B*ENNReal.ofReal
            (Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C.toReal*(t:ℝ)) := by sorry
