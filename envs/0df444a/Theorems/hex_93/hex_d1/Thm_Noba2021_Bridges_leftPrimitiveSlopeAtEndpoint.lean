-- Prove2me | Theorems.hex_93.hex_d1.Thm_Noba2021_Bridges_leftPrimitiveSlopeAtEndpoint
-- name    : Noba2021.Bridges.leftPrimitiveSlopeAtEndpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:56:52.375876+00:00
-- url     : https://prove2.me/theorems/93d13653-f8fb-5713-a7ce-192e1dde01bb
-- title:
--   A primitive has the left limiting slope of its integrand
-- statement:
--   Reflect the interval through its right endpoint and apply the right-sided primitive slope result.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_38.hex_00.Thm_Noba2021_Bridges_rightPrimitiveSlopeAtZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.leftPrimitiveSlopeAtEndpoint (w d : ℝ → ℝ) (a c : ℝ) (ha : 0<a)
    (hI : ∀ x∈Ioo 0 a, IntervalIntegrable d volume x a)
    (hP : ∀ x∈Ioo 0 a, w a-w x=∫ z in x..a,d z)
    (hd : Tendsto d (𝓝[<] a) (𝓝 c)) :
    Tendsto (fun x : ℝ => (w a-w x)/(a-x)) (𝓝[<] a) (𝓝 c) := by sorry
