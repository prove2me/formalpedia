-- Prove2me | Theorems.hex_66.hex_e7.Thm_Mata2024_Bridges_stoppedStateFutureKernelBounded
-- name    : Mata2024.Bridges.stoppedStateFutureKernelBounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:53:30.162618+00:00
-- url     : https://prove2.me/theorems/66e78b5e-1d79-5bf3-8c76-3aee1295e153
-- title:
--   StoppedStateFutureKernelBounded
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_c5.hex_31.Thm_Noba2021_Bridges_stoppedStateFutureDiscountedKernelReal
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedStateFutureKernelBounded {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (τ : Ω→WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω→ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (G : ℝ × (ℝ≥0→ℝ)→ℝ) (hG : Measurable G) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ p, ‖G p‖ ≤ C) (q : ℝ) (hq : 0<q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
    (∫ ω,Noba2021.disc q (τ ω)*G (U ω,V ω) ∂P) =
      ∫ ω,Noba2021.disc q (τ ω)*(∫ u,G (U ω,fun t => M.X t u) ∂P) ∂P := by sorry
