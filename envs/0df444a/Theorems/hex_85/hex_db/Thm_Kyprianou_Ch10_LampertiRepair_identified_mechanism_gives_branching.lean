-- Prove2me | Theorems.hex_85.hex_db.Thm_Kyprianou_Ch10_LampertiRepair_identified_mechanism_gives_branching
-- name    : Kyprianou.Ch10.LampertiRepair.identified_mechanism_gives_branching
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:58:10.0775+00:00
-- url     : https://prove2.me/theorems/85dbfd9d-1500-5066-b3d7-03e50f0a54db
-- title:
--   An identified Laplace cumulant implies the actual branching law
-- statement:
--   The affine transform factors in the initial mass; positive integer transforms identify the law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.identified_mechanism_gives_branching {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasIdentifiedMechanism Y T) : HasBranching Y := by
  sorry
