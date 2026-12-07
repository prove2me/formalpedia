-- Prove2me | Theorems.hex_63.hex_66.Thm_Kyprianou_Ch10_Draft_guard_mechanism_psi_at_zero
-- name    : Kyprianou.Ch10.Draft.guard_mechanism_psi_at_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:00:54.691681+00:00
-- url     : https://prove2.me/theorems/636633b5-7840-549e-acf9-af86f4965613
-- title:
--   guard mechanism psi at zero
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_mechanism_psi_at_zero :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) ∧
        (Kyprianou.Ch10.Mechanism.psi T 0 = 0 ↔ T.killing = 0) := by
  sorry
