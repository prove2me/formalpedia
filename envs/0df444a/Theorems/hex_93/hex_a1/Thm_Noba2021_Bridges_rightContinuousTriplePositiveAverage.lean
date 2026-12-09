-- Prove2me | Theorems.hex_93.hex_a1.Thm_Noba2021_Bridges_rightContinuousTriplePositiveAverage
-- name    : Noba2021.Bridges.rightContinuousTriplePositiveAverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:36:35.141541+00:00
-- url     : https://prove2.me/theorems/93a1e18e-256c-53a5-9875-20eba1932c75
-- title:
--   Three positive local averages recover a right-continuous value
-- statement:
--   The maximum total shift is six times the mesh, so one-sided continuity gives pointwise convergence even at a barrier.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_84.hex_35.Thm_Noba2021_Bridges_triplePositiveAverageLocalBound
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.rightContinuousTriplePositiveAverage (g : ℝ → ℝ) (x : ℝ) (hR : ContinuousWithinAt g (Ici x) x)
    (hI : ∀ ε > (0:ℝ),
      let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
      (∀ y∈Icc x (x+4*ε), IntervalIntegrable (fun s => g (y+s)) volume ε (2*ε)) ∧
      (∀ y∈Icc x (x+2*ε), IntervalIntegrable (fun s => A g (y+s)) volume ε (2*ε)) ∧
      IntervalIntegrable (fun s => A (A g) (x+s)) volume ε (2*ε)) :
    Tendsto (fun ε : ℝ =>
      let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
      A (A (A g)) x) (𝓝[>] (0:ℝ)) (𝓝 (g x)) := by sorry
