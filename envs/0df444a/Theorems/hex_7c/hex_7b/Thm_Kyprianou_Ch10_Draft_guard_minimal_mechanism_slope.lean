-- Prove2me | Theorems.hex_7c.hex_7b.Thm_Kyprianou_Ch10_Draft_guard_minimal_mechanism_slope
-- name    : Kyprianou.Ch10.Draft.guard_minimal_mechanism_slope
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:53:05.771565+00:00
-- url     : https://prove2.me/theorems/7c7bc166-1a2d-5efe-8291-213299092751
-- title:
--   guard minimal mechanism slope
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open Filter

theorem Kyprianou.Ch10.Draft.guard_minimal_mechanism_slope :
    ∀ (kappa : ℝ≥0),
      Kyprianou.Ch10.HasRightSlope
        (Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa) (-(kappa : ℝ)) := by
  sorry
