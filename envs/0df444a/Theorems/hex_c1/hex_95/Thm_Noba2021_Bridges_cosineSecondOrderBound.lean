-- Prove2me | Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
-- name    : Noba2021.Bridges.cosineSecondOrderBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:45:32.820516+00:00
-- url     : https://prove2.me/theorems/c195c47f-194e-58ca-bc8f-3df13273df5f
-- title:
--   Quadratic and bounded cosine remainder
-- statement:
--   The quantity one minus cosine is nonnegative, at most half the argument squared, and at most two.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
set_option autoImplicit false

theorem Noba2021.Bridges.cosineSecondOrderBound (z : ℝ) :
    0 ≤ 1 - Real.cos z ∧ 1 - Real.cos z ≤ z ^ 2 / 2 ∧ 1 - Real.cos z ≤ 2 := by sorry
