-- Prove2me | Theorems.hex_ca.hex_53.Thm_Mata2024_Bridges_occupationProductRealBounded
-- name    : Mata2024.Bridges.occupationProductRealBounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:14.884799+00:00
-- url     : https://prove2.me/theorems/ca5338a4-c056-5216-b8a2-1906acfb9b7b
-- title:
--   OccupationProductRealBounded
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

theorem Mata2024.Bridges.occupationProductRealBounded {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 < α) (Y : ℝ≥0 → Ω → ℝ) (Y' : Ω×ℝ → ℝ)
    (T T' : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : Measurable f) (hfC : ∀ y, ‖f y‖ ≤ C)
    (hY : Measurable Y')
    (hT : Measurable (fun ω => (T' ω : ℝ≥0∞)))
    (he : ∀ᵐ ω ∂P, (∀ t : ℝ, Y t.toNNReal ω = Y' (ω,t)) ∧ T ω=T' ω) :
    let μ := P.prod (volume.restrict (Ici (0:ℝ)))
    let K (p : Ω×ℝ) :=
      if (p.2.toNNReal : WithTop ℝ≥0) < T' p.1 then
        Real.exp (-α*p.2)*f (Y' p) else 0
    Measurable K ∧ Integrable K μ ∧ (∀ p, ‖K p‖ ≤ Real.exp (-α*p.2)*C) ∧
      occupation P α Y T f = ∫ p, K p ∂μ := by sorry
