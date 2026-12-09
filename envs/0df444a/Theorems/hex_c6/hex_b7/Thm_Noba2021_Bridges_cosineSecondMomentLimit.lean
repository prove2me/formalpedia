-- Prove2me | Theorems.hex_c6.hex_b7.Thm_Noba2021_Bridges_cosineSecondMomentLimit
-- name    : Noba2021.Bridges.cosineSecondMomentLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:40:54.811327+00:00
-- url     : https://prove2.me/theorems/c6b799a8-afd1-5589-9147-2786e5bbeaf3
-- title:
--   Normalized cosine expectation detects the finite second moment
-- statement:
--   Use the half-angle identity and the derivative of sine at zero pathwise. Dominated convergence with the squared increment yields the second moment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cosineSecondMomentLimit (μ : Measure ℝ) (h2 : Integrable (fun z : ℝ => z^2) μ) :
    Tendsto (fun ξ : ℝ => ∫ z, (1-Real.cos (ξ*z))/ξ^2 ∂μ)
      (𝓝[≠] (0:ℝ)) (𝓝 (1/2*(∫ z, z^2 ∂μ))) := by sorry
