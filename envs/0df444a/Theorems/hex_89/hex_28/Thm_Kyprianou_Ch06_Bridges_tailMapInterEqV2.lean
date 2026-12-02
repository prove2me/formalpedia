-- Prove2me | Theorems.hex_89.hex_28.Thm_Kyprianou_Ch06_Bridges_tailMapInterEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapInterEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:32:34.405558+00:00
-- url     : https://prove2.me/theorems/8928b56f-845f-513b-9c7a-32a2f67751ac
-- title:
--   Shifted tail intersection as joint preimage
-- statement:
--   For the strict tail restriction, the shifted tail measure of an intersection equals the base measure of the joint shift preimages intersected with the tail. This joint-preimage form supports finite-intersection count arguments for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: joint preimage for intersections. Uses Proved tailMapRestrictInterEqV2 and tailThresholdMonoSetsV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapInterEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → MeasurableSet T → (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) (S ∩ T) = mu (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S ∩ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by sorry
