-- Prove2me | Theorems.hex_ca.hex_36.Thm_Noba2021_Bridges_stieltjesZeroBeforeAnchor
-- name    : Noba2021.Bridges.stieltjesZeroBeforeAnchor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:21:28.260477+00:00
-- url     : https://prove2.me/theorems/ca36106b-4a42-522f-a81f-44537407b755
-- title:
--   A cumulative cash path with no prior value has no mass before the anchor
-- statement:
--   Use the zero left limit in the Stieltjes lower-ray formula.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesZeroBeforeAnchor (A : StieltjesFunction ℝ) (s : ℝ) (h : ∀ t < s, A t = 0) :
    A.measure (Iio s) = 0 := by sorry
