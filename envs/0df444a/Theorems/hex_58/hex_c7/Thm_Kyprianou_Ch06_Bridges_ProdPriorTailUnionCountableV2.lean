-- Prove2me | Theorems.hex_58.hex_c7.Thm_Kyprianou_Ch06_Bridges_ProdPriorTailUnionCountableV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorTailUnionCountableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:49:45.203493+00:00
-- url     : https://prove2.me/theorems/58c70c7e-b62f-5c78-96ee-cf1a098e5502
-- title:
--   Prior-tail split union stays countable
-- statement:
--   Splitting a countable marked set across the strict cut keeps the union countable; supports prior-tail partition counting for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: split union countability.

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorTailUnionCountableV2
    (E : Type) (s : NNReal) (A : Set (NNReal × E)) (hA : A.Countable) :
    ((A ∩ {a : NNReal × E | a.1 ≤ s}) ∪ (A ∩ {a : NNReal × E | s < a.1})).Countable := by sorry
