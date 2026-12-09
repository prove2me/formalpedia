-- Prove2me | Theorems.hex_a5.hex_b8.Thm_Noba2021_Bridges_rightSmoothedDerivativeAtZero
-- name    : Noba2021.Bridges.rightSmoothedDerivativeAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:30.444724+00:00
-- url     : https://prove2.me/theorems/a5b85435-60bb-5161-8b4b-2facc3fade2e
-- title:
--   Triple positive smoothing recovers the right derivative at zero
-- statement:
--   Compare against the tangent line on the short shift window and control the final two-chord error.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.rightSmoothedDerivativeAtZero (w : ℝ → ℝ) (hw : Continuous w) (β : ℝ)
    (hβ : Tendsto (fun x : ℝ => (w x-w 0)/x) (𝓝[>] 0) (𝓝 β)) :
    Tendsto (fun ε : ℝ =>
      let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
      deriv (A (A (A w))) 0) (𝓝[>] 0) (𝓝 β) := by sorry
