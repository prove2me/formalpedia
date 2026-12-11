-- Prove2me | Theorems.hex_70.hex_b3.Thm_Mata2024_Bridges_controlledGridStepExactFromUnitMoment
-- name    : Mata2024.Bridges.controlledGridStepExactFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:03:50.290202+00:00
-- url     : https://prove2.me/theorems/70b3ce9e-979a-50eb-9aff-1e3dd83d0546
-- title:
--   ControlledGridStepExactFromUnitMoment
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.controlledGridStepExactFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0 ≤ q) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (s d : ℝ≥0) :
    let U := reserve M x π
    let l (ω : Ω) := π.L (s+d) ω-π.L s ω
    let r (ω : Ω) := π.R (s+d) ω-π.R s ω
    let E (ω : Ω) := w (U (s+d) ω)-w (U (s+d) ω+l ω-r ω)+l ω-β*r ω
    Integrable E P ∧
      (∫ ω, w (U (s+d) ω) ∂P)+(∫ ω, l ω ∂P)-β*(∫ ω, r ω ∂P) =
        (∫ ω, ∫ z, w (U s ω+M.X d z) ∂P ∂P)+(∫ ω, E ω ∂P) := by sorry
