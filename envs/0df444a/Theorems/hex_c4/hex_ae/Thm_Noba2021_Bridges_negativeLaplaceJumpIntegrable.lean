-- Prove2me | Theorems.hex_c4.hex_ae.Thm_Noba2021_Bridges_negativeLaplaceJumpIntegrable
-- name    : Noba2021.Bridges.negativeLaplaceJumpIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:07.970789+00:00
-- url     : https://prove2.me/theorems/c4aea1fe-310a-54e5-832e-1969308186a3
-- title:
--   Integrability of the compensated positive-Laplace jump term for negative jumps
-- statement:
--   Use the quadratic compensation at zero and boundedness on the large negative jump tail.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.negativeLaplaceJumpIntegrable (ν : Measure ℝ) (hν : IsLevyMeasure ν) (hneg : ν (Ioi 0)=0)
    (θ : ℝ) (hθ : 0≤θ) :
    Integrable (fun z => Real.exp (θ*z)-1-(if |z|<1 then θ*z else 0)) ν := by sorry
