-- Prove2me | Theorems.hex_56.hex_03.Thm_Noba2021_Bridges_characteristicSecondOrderBound
-- name    : Noba2021.Bridges.characteristicSecondOrderBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:29:21.869647+00:00
-- url     : https://prove2.me/theorems/5603f757-7fa9-5256-b33a-75761904196d
-- title:
--   Quadratic exponential remainder in the closed left half-plane
-- statement:
--   Use the power-series remainder inside the unit disc and contractivity of the characteristic exponential outside it.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.characteristicSecondOrderBound (z : ℂ) (hz : z.re ≤ 0) : ‖Complex.exp z-1-z‖ ≤ 3*‖z‖^2 := by sorry
