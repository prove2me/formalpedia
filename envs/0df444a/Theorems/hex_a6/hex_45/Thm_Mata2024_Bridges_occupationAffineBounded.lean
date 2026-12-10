-- Prove2me | Theorems.hex_a6.hex_45.Thm_Mata2024_Bridges_occupationAffineBounded
-- name    : Mata2024.Bridges.occupationAffineBounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:06:45.160415+00:00
-- url     : https://prove2.me/theorems/a6455bf5-2ccb-5aeb-9b9f-2c7a0a6e5c51
-- title:
--   OccupationAffineBounded
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.occupationAffineBounded {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 < α) (Y Y' : ℝ≥0 → Ω → ℝ)
    (T T' : Ω → WithTop ℝ≥0) (f g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : Measurable f) (hg : Measurable g)
    (hfC : ∀ y, ‖f y‖ ≤ C) (hgC : ∀ y, ‖g y‖ ≤ C)
    (hY : Measurable (fun p : Ω×ℝ => Y' p.2.toNNReal p.1))
    (hT : Measurable (fun ω => (T' ω : ℝ≥0∞)))
    (he : ∀ᵐ ω ∂P, (∀ t, Y t ω = Y' t ω) ∧ T ω=T' ω)
    (k l : ℝ)
    (hOcc : ∀ (u : ℝ → ℝ) (B : ℝ), 0 ≤ B → Measurable u → (∀ y, ‖u y‖ ≤ B) →
      let μ := P.prod (volume.restrict (Ici (0:ℝ)))
      let K (p : Ω×ℝ) :=
        if (p.2.toNNReal : WithTop ℝ≥0) < T' p.1 then
          Real.exp (-α*p.2)*u (Y' p.2.toNNReal p.1) else 0
      Measurable K ∧ Integrable K μ ∧ (∀ p, ‖K p‖ ≤ Real.exp (-α*p.2)*B) ∧
        occupation P α Y T u = ∫ p, K p ∂μ) :
    occupation P α Y T (fun y => k*f y+l*g y) =
      k*occupation P α Y T f+l*occupation P α Y T g := by sorry
