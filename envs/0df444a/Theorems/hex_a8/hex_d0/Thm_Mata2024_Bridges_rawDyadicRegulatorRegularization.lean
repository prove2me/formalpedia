-- Prove2me | Theorems.hex_a8.hex_d0.Thm_Mata2024_Bridges_rawDyadicRegulatorRegularization
-- name    : Mata2024.Bridges.rawDyadicRegulatorRegularization
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:00.367139+00:00
-- url     : https://prove2.me/theorems/a8d08cd4-d4a4-5cb0-af5d-5bf2527caca5
-- title:
--   Raw Dyadic Regulator Regularization
-- statement:
--   Raw Dyadic Regulator Regularization. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawDyadicRegulatorRegularization {U : Type} [MeasurableSpace U] (A : ℝ≥0→U→ℝ) (hmA : ∀ t, Measurable (A t)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let D : Set ℝ≥0 := range (fun z : ℕ×ℕ => d z.1 z.2)
    let G (z : ℝ≥0×U) := limUnder atTop (fun n => A (d n (C n z.1)) z.2)
    Measurable G ∧ (∀ u, MonotoneOn (fun t => A t u) D → (∀ t ∈ D, 0 ≤ A t u) →
      Monotone (fun t => G (t,u)) ∧ 0 ≤ G (0,u) ∧
        (∀ t, ContinuousWithinAt (fun s => G (s,u)) (Ici t) t) ∧
        ∀ t, Tendsto (fun n => A (d n (C n t)) u) atTop (𝓝 (G (t,u)))) ∧
    ∀ u t, ContinuousWithinAt (fun s => A s u) (Ici t) t → G (t,u) = A t u := by sorry
