-- Prove2me | Theorems.hex_8d.hex_f4.Thm_Kyprianou_Ch10_Draft_guard_mechanism_psi_jumpfree_closed_form
-- name    : Kyprianou.Ch10.Draft.guard_mechanism_psi_jumpfree_closed_form
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:01.406777+00:00
-- url     : https://prove2.me/theorems/8df4f400-9ca2-5203-a642-f2aea7ea1f4c
-- title:
--   guard mechanism psi jumpfree closed form
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_mechanism_psi_jumpfree_closed_form :
    ∀ (q : ℝ≥0) (d : ℝ) (v : ℝ≥0) (theta : ℝ≥0),
      Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) theta
        = -(q : ℝ) - d * (theta : ℝ) + (v : ℝ) * (theta : ℝ) ^ (2 : ℕ) / 2 := by
  sorry
