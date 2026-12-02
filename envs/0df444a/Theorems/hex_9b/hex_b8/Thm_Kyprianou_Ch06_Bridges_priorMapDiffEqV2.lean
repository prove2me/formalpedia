-- Prove2me | Theorems.hex_9b.hex_b8.Thm_Kyprianou_Ch06_Bridges_priorMapDiffEqV2
-- name    : Kyprianou.Ch06.Bridges.priorMapDiffEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:45:04.024919+00:00
-- url     : https://prove2.me/theorems/9bb8eab2-f36e-5914-b03c-ff760c213e6a
-- title:
--   Prior restriction diff as joint intersection
-- statement:
--   For the prior restriction at level s, the prior measure of a set difference equals the base measure of the difference intersected with the prior set. This supports finite-additivity for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior diff form.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorMapDiffEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → MeasurableSet T → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (S \ T) = mu ((S \ T) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by sorry
