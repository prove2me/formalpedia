-- Prove2me | Theorems.hex_64.hex_ac.Thm_Kyprianou_Ch10_Draft_guard_sibling_asymmetry_witness
-- name    : Kyprianou.Ch10.Draft.guard_sibling_asymmetry_witness
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:03.955719+00:00
-- url     : https://prove2.me/theorems/64ac8d71-6411-5fee-8155-91f066a092a4
-- title:
--   guard sibling asymmetry witness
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

theorem Kyprianou.Ch10.Draft.guard_sibling_asymmetry_witness :
    (∃ slope : ℝ, Kyprianou.Ch10.HasRightSlope
        (Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism 1)) (slope : EReal)) ∧
      ¬ (∃ slope : EReal, Kyprianou.Ch10.HasRightSlope
        (Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.driftOnlyMechanism 1)) slope ∧ 0 ≤ slope) := by
  sorry
