-- Prove2me | Theorems.hex_6d.hex_ec.Thm_Kyprianou_Ch06_Bridges_priorRestrictUnionPosPreimageEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictUnionPosPreimageEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:59:40.568153+00:00
-- url     : https://prove2.me/theorems/6decf4a5-3885-53ad-8eff-68a395f77b92
-- title:
--   Prior restriction ignores union with positive-fiber preimages
-- statement:
--   Adding a positive-fiber preimage to a prior event does not change its prior mass: distribute the restriction over the union and kill the positive part, which is disjoint from the prior set.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Union stability of prior mass over positive-fiber preimages.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictUnionPosPreimageEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T Z : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → MeasurableSet Z → Z ⊆ {b : NNReal × ExcursionMarkV2 | 0 < b.1} → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∪ ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' Z)) = (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T)) := by sorry
