-- Prove2me | Theorems.hex_bd.hex_91.Thm_Noba2021_Bridges_nonpositiveRightCashSlope
-- name    : Noba2021.Bridges.nonpositiveRightCashSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:41:06.351629+00:00
-- url     : https://prove2.me/theorems/bd91ae01-a4f5-573a-b70c-16007ebee08b
-- title:
--   Nonpositive right cash slopes imply two-point comparison
-- statement:
--   Use the continuous right-slope fence against a constant.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.nonpositiveRightCashSlope (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (d : ℝ → ℝ) (hd : ∀ t ∈ Ico a b, d t ≤ 0)
    (hD : ∀ t ∈ Ico a b, Tendsto (fun ε : ℝ => (f (t+ε)-f t)/ε) (𝓝[>] 0) (𝓝 (d t))) :
    f b ≤ f a := by sorry
