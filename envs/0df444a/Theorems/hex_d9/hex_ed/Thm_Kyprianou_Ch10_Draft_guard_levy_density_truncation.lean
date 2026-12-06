-- Prove2me | Theorems.hex_d9.hex_ed.Thm_Kyprianou_Ch10_Draft_guard_levy_density_truncation
-- name    : Kyprianou.Ch10.Draft.guard_levy_density_truncation
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T05:54:05.79561+00:00
-- url     : https://prove2.me/theorems/d9ed57a4-1f2e-50c0-8660-491f47dfb8c4
-- title:
--   guard levy density truncation
-- statement:
--   Machine checkable certificate for the Chapter 10 round three audit. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 3 source fidelity and over-constraint audit

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.guard_levy_density_truncation :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
        (x t : Kyprianou.Ch10.Time) (ω : Ω),
        ¬((t : Kyprianou.Ch10.Mass) < Kyprianou.Ch10.Levy.firstStrictNegative X.path ω) →
        Kyprianou.Ch10.StageDConditioning.levyDensity X x t ω = 0 := by
  sorry
