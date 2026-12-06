-- Prove2me | Theorems.hex_d8.hex_54.Thm_Kyprianou_Ch10_Draft_guard_mechanism_psi_zero
-- name    : Kyprianou.Ch10.Draft.guard_mechanism_psi_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T05:52:51.465063+00:00
-- url     : https://prove2.me/theorems/d854ab84-ff0c-54df-b154-27731b65e94b
-- title:
--   guard mechanism psi zero
-- statement:
--   Machine checkable certificate for the Chapter 10 round three audit. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 3 source fidelity and over-constraint audit

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.guard_mechanism_psi_zero :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) := by
  sorry
