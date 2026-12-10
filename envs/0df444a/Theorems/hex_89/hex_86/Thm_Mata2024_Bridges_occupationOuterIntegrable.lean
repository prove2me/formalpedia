-- Prove2me | Theorems.hex_89.hex_86.Thm_Mata2024_Bridges_occupationOuterIntegrable
-- name    : Mata2024.Bridges.occupationOuterIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:40:35.317356+00:00
-- url     : https://prove2.me/theorems/89866a87-b96a-5574-886a-a96a1934e34d
-- title:
--   OccupationOuterIntegrable
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.occupationOuterIntegrable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 < α) (Y : ℝ≥0 → Ω → ℝ) (Z : Ω×ℝ→ℝ)
    (T T' : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : Measurable f) (hfC : ∀ y, ‖f y‖ ≤ C)
    (hY : Measurable Z) (hT : Measurable (fun ω => (T' ω : ℝ≥0∞)))
    (he : ∀ᵐ ω ∂P, (∀ t : ℝ, Y t.toNNReal ω = Z (ω,t)) ∧ T ω=T' ω) :
    Integrable (fun ω => ∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<T ω
      then Real.exp (-α*t)*f (Y t.toNNReal ω) else 0) P := by sorry
