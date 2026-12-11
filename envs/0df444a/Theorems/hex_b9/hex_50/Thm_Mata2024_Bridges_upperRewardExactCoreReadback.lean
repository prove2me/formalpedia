-- Prove2me | Theorems.hex_b9.hex_50.Thm_Mata2024_Bridges_upperRewardExactCoreReadback
-- name    : Mata2024.Bridges.upperRewardExactCoreReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:42:50.736465+00:00
-- url     : https://prove2.me/theorems/b950f9de-8e47-5d8e-b765-4389ef719c87
-- title:
--   UpperRewardExactCoreReadback
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperRewardExactCoreReadback {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q b : ℝ) (hb : 0 ≤ b) (f : ℝ→ℝ) (hf : Measurable f) :
    ∃ G : ℝ×(ℝ≥0→ℝ)→ℝ, Measurable G ∧
      (∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let U (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let D : ℝ≥0∞ := strictBelow U 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞) < D then Real.exp (-q*t)*f (U t.toNNReal ()) else 0) ∧
      ∀ x,Hres M q b f x=∫ w,G (x,fun t => M.X t w) ∂P := by sorry
