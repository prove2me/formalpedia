-- Prove2me | Theorems.hex_8a.hex_75.Thm_Kyprianou_Ch06_Bridges_tailMapApplyEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapApplyEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:16:20.610126+00:00
-- url     : https://prove2.me/theorems/8a757304-f6a8-5150-9773-0da4c560823b
-- title:
--   Tail shift map applied to restricted measure
-- statement:
--   For the strict tail restriction, evaluating the shifted measure at a measurable set equals evaluating the restricted measure at the shift preimage. This is the map-application identity for the tail in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail map evaluation. Uses Proved tailShiftMapMeasurableV2 and tailThresholdMonoSetsV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapApplyEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) T = (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T)) := by sorry
