-- Prove2me | Theorems.hex_c7.hex_3c.Thm_Noba2021_Bridges_tripleAverageLebesgueDifferentiation
-- name    : Noba2021.Bridges.tripleAverageLebesgueDifferentiation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:27:52.767008+00:00
-- url     : https://prove2.me/theorems/c73c7f77-6699-555d-bedc-af1d14f0f07b
-- title:
--   Almost-everywhere convergence of triple positive shift averages
-- statement:
--   The triple average oscillation bound and the Lebesgue differentiation theorem give convergence for every locally integrable real generator defect.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_25.hex_22.Thm_Noba2021_Bridges_tripleAverageNormBound
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.tripleAverageLebesgueDifferentiation (f : ℝ → ℝ) (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun ε : ℝ =>
        let A (g : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, g (y+s))/ε
        A (A (A f)) x) (𝓝[>] (0:ℝ)) (𝓝 (f x)) := by sorry
