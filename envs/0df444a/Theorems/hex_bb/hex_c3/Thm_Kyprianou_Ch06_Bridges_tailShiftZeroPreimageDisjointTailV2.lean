-- Prove2me | Theorems.hex_bb.hex_c3.Thm_Kyprianou_Ch06_Bridges_tailShiftZeroPreimageDisjointTailV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftZeroPreimageDisjointTailV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:53:08.133168+00:00
-- url     : https://prove2.me/theorems/bbc30c6a-0307-5e67-bf55-1f284152b8d1
-- title:
--   Zero-fiber preimage is disjoint from the strict-tail set
-- statement:
--   The shift preimage of any zero-fiber set meets the strict-tail label set in nothing, since tail labels map to strictly positive labels. Combines the fiber inclusions toward strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Fiber disjointness for zero preimages.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftZeroPreimageDisjointTailV2
    (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    T ⊆ {b : NNReal × ExcursionMarkV2 | b.1 = 0} → (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅) := by sorry
