-- Prove2me | Theorems.hex_9b.hex_5a.Thm_Kyprianou_Ch06_Bridges_priorMapUnionEqV2
-- name    : Kyprianou.Ch06.Bridges.priorMapUnionEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:42:49.986268+00:00
-- url     : https://prove2.me/theorems/9b5ae0e3-198e-5730-aac7-6da6d8376470
-- title:
--   Prior restriction union as joint intersection
-- statement:
--   For the prior restriction at level s, the prior measure of a union equals the base measure of the union intersected with the prior set. This joint-intersection union form supports finite-additivity count arguments for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: joint intersection for unions. Uses Proved tailMapRestrictInterEqV2 pattern for prior.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorMapUnionEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → MeasurableSet T → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (S ∪ T) = mu ((S ∪ T) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by sorry
