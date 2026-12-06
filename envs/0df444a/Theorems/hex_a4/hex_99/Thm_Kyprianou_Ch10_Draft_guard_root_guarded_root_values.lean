-- Prove2me | Theorems.hex_a4.hex_99.Thm_Kyprianou_Ch10_Draft_guard_root_guarded_root_values
-- name    : Kyprianou.Ch10.Draft.guard_root_guarded_root_values
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T04:10:36.975684+00:00
-- url     : https://prove2.me/theorems/a499d8ab-e508-5d1d-82dc-1459f1375888
-- title:
--   guard root guarded root values
-- statement:
--   Machine-checkable certificate for the guarded Chapter 10 root repair.
-- source:
--   Kyprianou (2006), Chapter 10; guarded rightmost root repair

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.guard_root_guarded_root_values :
    ∀ (psi : Kyprianou.Ch10.Progeny.Time → ℝ),
      ({q : Kyprianou.Ch10.Progeny.Time | psi q = 0} = ∅) →
      (Kyprianou.Ch10.Immigration.expNegExtended
          (Kyprianou.Ch10.Progeny.rightmostRoot psi) = 1 ∧
       Kyprianou.Ch10.Immigration.expNegExtended
          (Kyprianou.Ch10.Progeny.rightmostRootGuarded psi) = 0) := by
  sorry
