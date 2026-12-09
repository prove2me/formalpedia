-- Prove2me | Theorems.hex_56.hex_54.Thm_Noba2021_Bridges_derivativeOnConstantRight
-- name    : Noba2021.Bridges.derivativeOnConstantRight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:58:20.001066+00:00
-- url     : https://prove2.me/theorems/565413d5-fa14-5a3f-bac1-228782e2337c
-- title:
--   A constant right tail has zero derivative at and above its endpoint
-- statement:
--   Compare the right derivative with the constant function where differentiability holds; otherwise the formal derivative is zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.derivativeOnConstantRight (f : ℝ → ℝ) (a c : ℝ) (hf : ∀ x ≥ a, f x = c) :
    ∀ x ≥ a, deriv f x = 0 := by sorry
