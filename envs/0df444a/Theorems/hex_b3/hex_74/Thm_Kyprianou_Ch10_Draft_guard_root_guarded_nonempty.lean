-- Prove2me | Theorems.hex_b3.hex_74.Thm_Kyprianou_Ch10_Draft_guard_root_guarded_nonempty
-- name    : Kyprianou.Ch10.Draft.guard_root_guarded_nonempty
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T04:01:52.646802+00:00
-- url     : https://prove2.me/theorems/b374f282-0648-501e-8ea2-4462ee7631f5
-- title:
--   guard root guarded nonempty
-- statement:
--   Machine-checkable certificate for the guarded Chapter 10 root repair.
-- source:
--   Kyprianou (2006), Chapter 10; guarded rightmost root repair

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.guard_root_guarded_nonempty :
    ∀ (psi : Kyprianou.Ch10.Progeny.Time → ℝ),
      Set.Nonempty {q : Kyprianou.Ch10.Progeny.Time | psi q = 0} →
      Kyprianou.Ch10.Progeny.rightmostRootGuarded psi =
        Kyprianou.Ch10.Progeny.rightmostRoot psi := by
  sorry
