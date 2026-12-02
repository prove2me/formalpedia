-- Prove2me | Theorems.hex_a5.hex_b6.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageUnivEqV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPreimageUnivEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:17:00.261154+00:00
-- url     : https://prove2.me/theorems/a5b644a6-eb69-5961-8e01-864c2cc70d46
-- title:
--   Tail shift preimage of univ is univ
-- statement:
--   The strict-tail shift preimage of univ is univ. Completes preimage algebra for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: shift preimage univ.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPreimageUnivEqV2
    (s : NNReal) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (Set.univ : Set (NNReal × ExcursionMarkV2)) = Set.univ) := by sorry
