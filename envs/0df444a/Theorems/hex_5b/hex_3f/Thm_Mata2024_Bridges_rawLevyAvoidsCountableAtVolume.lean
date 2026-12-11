-- Prove2me | Theorems.hex_5b.hex_3f.Thm_Mata2024_Bridges_rawLevyAvoidsCountableAtVolume
-- name    : Mata2024.Bridges.rawLevyAvoidsCountableAtVolume
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:41:40.594639+00:00
-- url     : https://prove2.me/theorems/5b3f72d0-1bc5-5581-8c8c-edd62129af01
-- title:
--   RawLevyAvoidsCountableAtVolume
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawLevyAvoidsCountableAtVolume {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    :
    let μ := P.prod (volume.restrict (Ici (0:ℝ)))
    ∃ V : Ω×ℝ→ℝ, Measurable V ∧ (∀ᵐ ω ∂P, ∀ t,V (ω,t)=M.X t.toNNReal ω) ∧
      ∀ A : Set ℝ, A.Countable → ∀ᵐ z ∂μ, V z ∉ A := by sorry
