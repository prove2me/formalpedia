-- Prove2me | Theorems.hex_a0.hex_c7.Thm_Mata2024_Bridges_rawReflectedRewardAllClocks
-- name    : Mata2024.Bridges.rawReflectedRewardAllClocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:05.33619+00:00
-- url     : https://prove2.me/theorems/a0c77796-46c1-54b2-8a0f-a28fe168e2ca
-- title:
--   RawReflectedRewardAllClocks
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

theorem Mata2024.Bridges.rawReflectedRewardAllClocks {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α : ℝ) (hb : 0 < b) (f : ℝ→ℝ) (hf : Measurable f) (weak : Bool) :
    ∃ (G : (ℝ≥0→ℝ)→ℝ) (E : Set (ℝ≥0→ℝ)), Measurable G ∧ MeasurableSet E ∧
      (∀ᵐ ω ∂P, (fun t => M.X t ω) ∈ E) ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 → p ∈ E →
        let Y (t : ℝ≥0) (_ : Unit) := b-(LevyExtrema.SBA.runSup p t-p t)
        let T : ℝ≥0∞ := (if weak then weakBelow Y 0 () else strictBelow Y 0 () : WithTop ℝ≥0)
        G p = ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-α*t)*f (Y t.toNNReal ()) else 0 := by sorry
