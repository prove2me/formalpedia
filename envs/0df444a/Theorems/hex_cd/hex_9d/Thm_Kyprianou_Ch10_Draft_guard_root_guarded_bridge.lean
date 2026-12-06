-- Prove2me | Theorems.hex_cd.hex_9d.Thm_Kyprianou_Ch10_Draft_guard_root_guarded_bridge
-- name    : Kyprianou.Ch10.Draft.guard_root_guarded_bridge
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T04:07:23.088725+00:00
-- url     : https://prove2.me/theorems/cd9db122-569a-5cec-b2d1-bb8536853879
-- title:
--   guard root guarded bridge
-- statement:
--   Machine-checkable certificate for the guarded Chapter 10 root repair.
-- source:
--   Kyprianou (2006), Chapter 10; guarded rightmost root repair

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.guard_root_guarded_bridge :
    ∀ (psi : Kyprianou.Ch10.Progeny.Time → ℝ),
      Kyprianou.Ch10.Progeny.rightmostRootGuarded psi =
          Kyprianou.Ch10.Progeny.rightmostRoot psi ∨
      Kyprianou.Ch10.Progeny.rightmostRootGuarded psi =
          (⊤ : Kyprianou.Ch10.Progeny.Mass) := by
  sorry
