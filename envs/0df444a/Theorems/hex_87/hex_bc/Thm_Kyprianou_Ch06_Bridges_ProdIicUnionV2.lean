-- Prove2me | Theorems.hex_87.hex_bc.Thm_Kyprianou_Ch06_Bridges_ProdIicUnionV2
-- name    : Kyprianou.Ch06.Bridges.ProdIicUnionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:09:30.007744+00:00
-- url     : https://prove2.me/theorems/87bc63e0-6648-5273-b63b-86affc4015e0
-- title:
--   Prior and tail product sets cover everything
-- statement:
--   For fixed local-time level every marked label is either prior or strict tail by its first coordinate. Lifts the NNReal cover to the marked excursion space for e7998f18.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; product strict-cut cover.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdIicUnionV2
    (E : Type) (s : NNReal) :
    {a : NNReal × E | a.1 ≤ s} ∪ {a : NNReal × E | s < a.1} = Set.univ := by sorry
