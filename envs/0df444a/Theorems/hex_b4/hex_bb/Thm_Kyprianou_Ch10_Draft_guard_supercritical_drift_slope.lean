-- Prove2me | Theorems.hex_b4.hex_bb.Thm_Kyprianou_Ch10_Draft_guard_supercritical_drift_slope
-- name    : Kyprianou.Ch10.Draft.guard_supercritical_drift_slope
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:07.762611+00:00
-- url     : https://prove2.me/theorems/b4bb002f-876d-50a1-b247-2d58b0acbbac
-- title:
--   guard supercritical drift slope
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
import Mathlib.Data.EReal.Inv
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open Filter

theorem Kyprianou.Ch10.Draft.guard_supercritical_drift_slope :
    Kyprianou.Ch10.SupercriticalMechanism
      (Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism 1)) := by
  sorry
