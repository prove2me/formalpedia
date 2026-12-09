-- Prove2me | Theorems.hex_6e.hex_18.Thm_Noba2021_Bridges_truncatedCosineMomentLower
-- name    : Noba2021.Bridges.truncatedCosineMomentLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:45:32.308376+00:00
-- url     : https://prove2.me/theorems/6e180eff-a7d8-5801-92a7-c62e89678a7f
-- title:
--   Cosine-kernel lower bound for large arguments
-- statement:
--   The truncated nonnegative cosine kernel controls a positive constant times the magnitude of every argument with magnitude at least one.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.truncatedCosineMomentLower (x : ℝ) (hx : 1 ≤ |x|) :
    ENNReal.ofReal ((1 - Real.cos (1/2)) / 2 * |x|) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1-Real.cos (t*x))/t^2) ∂volume := by sorry
