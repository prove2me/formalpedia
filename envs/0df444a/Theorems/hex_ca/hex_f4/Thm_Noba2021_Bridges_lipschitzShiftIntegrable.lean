-- Prove2me | Theorems.hex_ca.hex_f4.Thm_Noba2021_Bridges_lipschitzShiftIntegrable
-- name    : Noba2021.Bridges.lipschitzShiftIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:11:45.809425+00:00
-- url     : https://prove2.me/theorems/caf440a7-3ecf-5a35-88b8-d87f21b053cc
-- title:
--   Lipschitz payoff is integrable under every finite first-moment law
-- statement:
--   The shifted payoff has an affine bound in the absolute increment, so the first moment supplies integrability.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.lipschitzShiftIntegrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) (w : ℝ → ℝ)
    (L : ℝ≥0) (hw : LipschitzWith L w) (x : ℝ) :
    Integrable (fun z => w (x+z)) μ := by sorry
