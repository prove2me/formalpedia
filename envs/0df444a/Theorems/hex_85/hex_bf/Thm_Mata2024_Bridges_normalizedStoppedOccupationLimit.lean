-- Prove2me | Theorems.hex_85.hex_bf.Thm_Mata2024_Bridges_normalizedStoppedOccupationLimit
-- name    : Mata2024.Bridges.normalizedStoppedOccupationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:58:59.027952+00:00
-- url     : https://prove2.me/theorems/85bfa50a-5e92-53ce-be83-e0f9a86181de
-- title:
--   NormalizedStoppedOccupationLimit
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.normalizedStoppedOccupationLimit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω→WithTop ℝ≥0) (hmτ : Measurable (fun ω => (τ ω : ℝ≥0∞)))
    (hTp : ∀ᵐ ω ∂P, (0:ℝ≥0∞)<(τ ω : ℝ≥0∞))
    (α C x : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Continuous f) (hB : ∀ y, ‖f y‖≤C) :
    Tendsto (fun t : ℝ => occupation P α (fun u ω => x+M.X u ω)
      (fun ω => min (τ ω) (t.toNNReal:WithTop ℝ≥0)) f/t) (𝓝[>]0) (𝓝 (f x)) := by sorry
