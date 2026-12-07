-- Prove2me | Theorems.hex_57.hex_37.Thm_Kyprianou_Ch10_Draft_guard_cumulant_ode_initial_identity
-- name    : Kyprianou.Ch10.Draft.guard_cumulant_ode_initial_identity
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:11.836071+00:00
-- url     : https://prove2.me/theorems/57378f2e-56ab-5cba-b5dd-2a16e146f933
-- title:
--   guard cumulant ode initial identity
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_cumulant_ode_initial_identity :
    ∀ (u : ℝ → ℝ≥0 → ℝ) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Mechanism.HasCumulantODE u T →
        (∀ theta : ℝ≥0, u 0 theta = (theta : ℝ)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ theta : ℝ≥0, 0 ≤ u t theta) := by
  sorry
