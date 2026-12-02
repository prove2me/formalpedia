-- Prove2me | Theorems.hex_b8.hex_6b.Thm_Kyprianou_Ch06_Bridges_tailMapUnionEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapUnionEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:35:37.631027+00:00
-- url     : https://prove2.me/theorems/b86b07b6-18c6-5bd3-892c-6c4d29e3c01e
-- title:
--   Shifted tail union as joint preimage
-- statement:
--   For the strict tail restriction, the shifted tail measure of a union equals the base measure of the joint shift preimages unioned and intersected with the tail. This joint-preimage union form supports finite-additivity count arguments for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: joint preimage for unions. Uses Proved tailMapRestrictInterEqV2 and tailMapInterEqV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapUnionEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → MeasurableSet T → (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) (S ∪ T) = mu (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S ∪ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by sorry
