-- Prove2me | Theorems.hex_75.hex_a8.Thm_Noba2021_Bridges_discountedAffineDividendChordVanishes
-- name    : Noba2021.Bridges.discountedAffineDividendChordVanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:51.700522+00:00
-- url     : https://prove2.me/theorems/75a86177-292e-58b9-b56a-97818d83648f
-- title:
--   Positive charged dividend cells eventually have zero correction
-- statement:
--   The smooth payoff is affine with unit slope above the cutoff and the other regulator has no simultaneous jump.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_d3.hex_58.Thm_Noba2021_Bridges_upperDividendCellSlopeEventuallyOne
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedAffineDividendChordVanishes (w : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (h : ∀ z≥a,w z=w a+(z-a))
    (y l r c : ℕ → ℝ) (hl : ∀ n, 0<l n)
    (hY : Tendsto y atTop (𝓝 b)) (hR : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => c n*(1-(w (y n+l n-r n)-w (y n-r n))/l n)) atTop (𝓝 0) := by sorry
