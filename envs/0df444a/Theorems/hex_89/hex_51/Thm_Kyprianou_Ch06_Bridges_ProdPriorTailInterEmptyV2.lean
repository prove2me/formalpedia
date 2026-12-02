-- Prove2me | Theorems.hex_89.hex_51.Thm_Kyprianou_Ch06_Bridges_ProdPriorTailInterEmptyV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorTailInterEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:46:08.218394+00:00
-- url     : https://prove2.me/theorems/89517594-89f1-5246-a199-61439ae189c4
-- title:
--   Prior and tail intersect in nothing
-- statement:
--   No marked label can lie both at or below s and strictly above s; empty-intersection version supporting the prior-tail partition for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: empty intersection.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorTailInterEmptyV2
    (E : Type) (s : NNReal) :
    ({a : NNReal × E | a.1 ≤ s} ∩ {a : NNReal × E | s < a.1} : Set (NNReal × E)) = ∅ := by sorry
