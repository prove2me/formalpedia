-- Prove2me | Theorems.hex_d6.hex_3f.Thm_Noba2021_Bridges_exponentialArrivalIsDiffuse
-- name    : Noba2021.Bridges.exponentialArrivalIsDiffuse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:58.939976+00:00
-- url     : https://prove2.me/theorems/d63fa8df-6d83-59b6-a9c1-a97e62b79574
-- title:
--   Exponential arrival avoids singletons
-- statement:
--   Use absolute continuity of the exponential distribution to remove competing-exit ties.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.exponentialArrivalIsDiffuse (r : ℝ) : NullSingletonClass (expMeasure r) := by sorry
