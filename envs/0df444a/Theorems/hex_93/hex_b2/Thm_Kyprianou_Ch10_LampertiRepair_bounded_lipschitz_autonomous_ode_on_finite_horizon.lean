-- Prove2me | Theorems.hex_93.hex_b2.Thm_Kyprianou_Ch10_LampertiRepair_bounded_lipschitz_autonomous_ode_on_finite_horizon
-- name    : Kyprianou.Ch10.LampertiRepair.bounded_lipschitz_autonomous_ode_on_finite_horizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:56:55.581112+00:00
-- url     : https://prove2.me/theorems/93b2aa80-5dbe-5431-b3a7-9367e9252cfa
-- title:
--   A bounded globally Lipschitz vector field has a solution on a finite horizon
-- statement:
--   Apply Picard–Lindelöf on a ball sized by the uniform bound times the horizon.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.ODE.ExistUnique

open Set Metric
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.bounded_lipschitz_autonomous_ode_on_finite_horizon (F : ℝ → ℝ) (K B : ℝ≥0)
    (hK : LipschitzWith K F) (hB : ∀ x, ‖F x‖ ≤ (B : ℝ))
    (x T : ℝ) (hT : 0 ≤ T) :
    ∃ y : ℝ → ℝ, y 0 = x ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t := by sorry
