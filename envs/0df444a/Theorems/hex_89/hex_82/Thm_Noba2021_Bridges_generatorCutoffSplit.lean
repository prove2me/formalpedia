-- Prove2me | Theorems.hex_89.hex_82.Thm_Noba2021_Bridges_generatorCutoffSplit
-- name    : Noba2021.Bridges.generatorCutoffSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:41:47.773267+00:00
-- url     : https://prove2.me/theorems/8982861e-77ca-57ce-a9e0-06e46e2bd510
-- title:
--   Two-sided generator split at an arbitrary small jump cutoff
-- statement:
--   Separate the centered small-jump Taylor remainder from finite-rate uncompensated large jumps and expose the exact compensating drift correction.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.generatorCutoffSplit (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (w d : ℝ → ℝ)
    (x η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) (hI : Integrable (jumpIntegrand w d x) μ) :
    let S := {z : ℝ | |z| < η}
    let A := {z : ℝ | η ≤ |z|}
    let c (z : ℝ) := if |z| < 1 then z else 0
    (∫ z, jumpIntegrand w d x z ∂μ) =
      (∫ z in S, (w (x+z)-w x-d x*z) ∂μ) +
        (∫ z in A, (w (x+z)-w x) ∂μ) - d x*(∫ z in A, c z ∂μ) := by sorry
