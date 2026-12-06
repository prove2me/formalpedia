-- Prove2me | Theorems.hex_6c.hex_37.Thm_Kyprianou_Ch10_Draft_guard_mechanism_killing_anchor
-- name    : Kyprianou.Ch10.Draft.guard_mechanism_killing_anchor
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T05:58:33.107459+00:00
-- url     : https://prove2.me/theorems/6c374c23-e69b-5b07-b41b-26f8c46f5957
-- title:
--   guard mechanism killing anchor
-- statement:
--   Machine checkable certificate for the Chapter 10 round three audit. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 3 source fidelity and over-constraint audit

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_mechanism_killing_anchor :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Mechanism.psi T 0 = 0 ↔ T.killing = 0 := by
  sorry
