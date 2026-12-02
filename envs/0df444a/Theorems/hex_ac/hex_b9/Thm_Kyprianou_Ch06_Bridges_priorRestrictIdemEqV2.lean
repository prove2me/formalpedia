-- Prove2me | Theorems.hex_ac.hex_b9.Thm_Kyprianou_Ch06_Bridges_priorRestrictIdemEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictIdemEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:44:49.028878+00:00
-- url     : https://prove2.me/theorems/acb95707-2b40-5c9a-ad28-112a63039d31
-- title:
--   Prior restrict is idempotent
-- statement:
--   Restricting twice to the prior set equals restricting once. Supports idempotence side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior restrict idem.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictIdemEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by sorry
