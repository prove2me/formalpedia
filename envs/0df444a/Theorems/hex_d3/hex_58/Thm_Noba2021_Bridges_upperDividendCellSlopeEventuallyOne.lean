-- Prove2me | Theorems.hex_d3.hex_58.Thm_Noba2021_Bridges_upperDividendCellSlopeEventuallyOne
-- name    : Noba2021.Bridges.upperDividendCellSlopeEventuallyOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:08.220162+00:00
-- url     : https://prove2.me/theorems/d3586712-2098-5425-a877-998554b03045
-- title:
--   Exact upper-dividend slope in sufficiently fine controlled ledger cells
-- statement:
--   At points carrying dividend measure the post-control reserve approaches the higher barrier and any simultaneous injection vanishes. The dividend chord is then in the affine part of the payoff.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.upperDividendCellSlopeEventuallyOne (w : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hUpper : ∀ z≥a, w z=w a+(z-a))
    (y l r : ℕ → ℝ) (hl : ∀ n, 0≤l n)
    (hY : Tendsto y atTop (𝓝 b)) (hR : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, w (y n+l n-r n)-w (y n-r n)=l n := by sorry
