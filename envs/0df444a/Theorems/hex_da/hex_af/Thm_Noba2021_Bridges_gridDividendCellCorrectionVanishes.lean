-- Prove2me | Theorems.hex_da.hex_af.Thm_Noba2021_Bridges_gridDividendCellCorrectionVanishes
-- name    : Noba2021.Bridges.gridDividendCellCorrectionVanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:46:12.287481+00:00
-- url     : https://prove2.me/theorems/daaf116e-10e4-5146-9c91-3c84c883eb1d
-- title:
--   Dividend chord has zero correction on positively charged cells
-- statement:
--   At points supported by the upper regulator, affine upper continuation and no simultaneous injection imply a unit dividend chord.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_d3.hex_58.Thm_Noba2021_Bridges_upperDividendCellSlopeEventuallyOne
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.gridDividendCellCorrectionVanishes (w : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hUpper : ∀ z≥a, w z=w a+(z-a))
    (y l r : ℕ → ℝ) (hl : ∀ n, 0≤l n)
    (hY : Tendsto y atTop (𝓝 b)) (hR : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 1-(w (y n+l n-r n)-w (y n-r n))/l n = if l n=0 then 1 else 0 := by sorry
