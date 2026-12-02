-- Prove2me | Theorems.hex_d1.hex_3d.Thm_Kyprianou_Ch06_Bridges_ProdPriorTailCoverV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorTailCoverV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:34:09.889396+00:00
-- url     : https://prove2.me/theorems/d13d5f02-fbec-5f07-bcb6-8859153638f1
-- title:
--   Prior and tail labels cover the product
-- statement:
--   Every marked label is either at or below s or strictly above s, so prior and tail sets cover the whole product.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: cover step for prior/tail split.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorTailCoverV2
    (E : Type) (s : NNReal) :
    ({a : NNReal × E | a.1 ≤ s} : Set (NNReal × E)) ∪ ({a : NNReal × E | s < a.1} : Set (NNReal × E)) = Set.univ := by sorry
