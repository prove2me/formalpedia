-- Prove2me | Theorems.hex_52.hex_55.Thm_Kyprianou_Ch06_Bridges_tailMapEmptyEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapEmptyEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:21:38.889259+00:00
-- url     : https://prove2.me/theorems/52551ea2-2a41-56f0-8ae0-81af57b8d5bc
-- title:
--   Shifted tail map of empty is zero
-- statement:
--   The strict-tail shifted measure of the empty set is zero. Supports null-mass side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail map empty.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapEmptyEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) ∅ = 0) := by sorry
