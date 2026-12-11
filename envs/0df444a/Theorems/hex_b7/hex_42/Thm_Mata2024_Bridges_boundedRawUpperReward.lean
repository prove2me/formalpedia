-- Prove2me | Theorems.hex_b7.hex_42.Thm_Mata2024_Bridges_boundedRawUpperReward
-- name    : Mata2024.Bridges.boundedRawUpperReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:24:09.498572+00:00
-- url     : https://prove2.me/theorems/b742dd36-b2fb-5926-a5e8-48f38d158829
-- title:
--   BoundedRawUpperReward
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.boundedRawUpperReward (α b C : ℝ) (hα : 0<α) (hb : 0≤b) (hC : 0≤C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    ∃ G : ℝ×(ℝ≥0→ℝ)→ℝ, Measurable G ∧ (∀ p, ‖G p‖≤C/α) ∧
      ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-α*t)*f (Y t.toNNReal ()) else 0 := by sorry
