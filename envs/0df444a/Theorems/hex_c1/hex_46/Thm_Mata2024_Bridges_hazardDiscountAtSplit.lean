-- Prove2me | Theorems.hex_c1.hex_46.Thm_Mata2024_Bridges_hazardDiscountAtSplit
-- name    : Mata2024.Bridges.hazardDiscountAtSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:33:30.385941+00:00
-- url     : https://prove2.me/theorems/c1468f91-6d70-5fe9-a086-742f5dd5ced0
-- title:
--   Hazard Discount At Split
-- statement:
--   Hazard Discount At Split. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Mata2024.Bridges.hazardDiscountAtSplit (q : ℝ → ℝ) (hq : LocallyIntegrable q volume)
    (s t : ℝ) :
    Real.exp (-(∫ u in (0:ℝ)..(s+t),q u)) =
      Real.exp (-(∫ u in (0:ℝ)..s,q u))*Real.exp (-(∫ u in (0:ℝ)..t,q (s+u))) := by sorry
