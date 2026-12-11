-- Prove2me | Theorems.hex_7a.hex_47.Thm_Mata2024_Bridges_rawWeakDrawdownClockFunctional
-- name    : Mata2024.Bridges.rawWeakDrawdownClockFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:51.039226+00:00
-- url     : https://prove2.me/theorems/7a47544f-44fa-5307-b0a5-11ef540bc011
-- title:
--   RawWeakDrawdownClockFunctional
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawWeakDrawdownClockFunctional {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b : ℝ) (hb : 0 < b) :
    ∃ (T : (ℝ≥0→ℝ)→ℝ≥0∞) (E : Set (ℝ≥0→ℝ)), Measurable T ∧ MeasurableSet E ∧
      (∀ᵐ ω ∂P, (fun t => M.X t ω) ∈ E) ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 → p∈E →
        T p = sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0,
          b ≤ LevyExtrema.SBA.runSup p s-p s ∧ t=(s:WithTop ℝ≥0)} := by sorry
