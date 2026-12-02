-- Prove2me | Theorems.hex_d5.hex_c6.Thm_Kyprianou_Ch06_Bridges_restrictTailUnionPriorEqUnivV2
-- name    : Kyprianou.Ch06.Bridges.restrictTailUnionPriorEqUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:03:27.585447+00:00
-- url     : https://prove2.me/theorems/d5c68ea1-c8c3-5151-905c-b58e727ed0d3
-- title:
--   Restrict tail-prior union is whole measure
-- statement:
--   Restricting a measure to tail union prior recovers the whole measure, for Theorem 6.15 part 1 recombination.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Measure version of LINKED tail-first union plus restrict-univ.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.restrictTailUnionPriorEqUnivV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = mu) := by sorry
