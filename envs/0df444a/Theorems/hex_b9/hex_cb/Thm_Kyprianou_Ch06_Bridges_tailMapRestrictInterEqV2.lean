-- Prove2me | Theorems.hex_b9.hex_cb.Thm_Kyprianou_Ch06_Bridges_tailMapRestrictInterEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapRestrictInterEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:25:10.62082+00:00
-- url     : https://prove2.me/theorems/b9cb4623-f84f-5d9e-a9ed-a7f435a6c188
-- title:
--   Shifted tail measure as intersection with tail
-- statement:
--   For the strict tail restriction, the shifted tail measure at a measurable set equals the base measure of the shift preimage intersected with the tail. This unfolds the tail map for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: shifted tail as tail intersection. Uses Proved tailMapApplyEqV2 and tailThresholdMonoSetsV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapRestrictInterEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) T = mu (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by sorry
