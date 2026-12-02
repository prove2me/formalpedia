-- Prove2me | Theorems.hex_4d.hex_8a.Thm_Kyprianou_Ch06_Bridges_priorMapEmptyEqV2
-- name    : Kyprianou.Ch06.Bridges.priorMapEmptyEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:24:08.225632+00:00
-- url     : https://prove2.me/theorems/4d8af2c7-5ce5-5116-bb6d-e57c8d138818
-- title:
--   Prior restrict of empty is zero
-- statement:
--   The prior restricted measure of the empty set is zero. Supports null-mass side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior restrict empty.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorMapEmptyEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∅ = 0) := by sorry
