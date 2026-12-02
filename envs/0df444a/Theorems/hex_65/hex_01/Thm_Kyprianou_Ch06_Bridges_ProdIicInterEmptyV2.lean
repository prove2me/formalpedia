-- Prove2me | Theorems.hex_65.hex_01.Thm_Kyprianou_Ch06_Bridges_ProdIicInterEmptyV2
-- name    : Kyprianou.Ch06.Bridges.ProdIicInterEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:11:38.627667+00:00
-- url     : https://prove2.me/theorems/6501e910-f6d6-5aae-9c30-59ad94fe0aeb
-- title:
--   Prior and tail product sets are disjoint
-- statement:
--   No marked label is both prior and strict tail by its first coordinate. Companion to the product cover for e7998f18.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; product strict-cut disjointness.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdIicInterEmptyV2
    (E : Type) (s : NNReal) :
    {a : NNReal × E | a.1 ≤ s} ∩ {a : NNReal × E | s < a.1} = ∅ := by sorry
