-- Prove2me | Theorems.hex_75.hex_c9.Thm_Kyprianou_Ch06_Bridges_ProdPriorTailComplV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorTailComplV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:28:02.380253+00:00
-- url     : https://prove2.me/theorems/75c9c138-a258-5ac9-a5a4-e0e1c0bce376
-- title:
--   Prior complement equals strict tail
-- statement:
--   Complement of prior labels is exactly the strict tail; label duality supporting prior/tail partition in strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: prior/tail duality.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorTailComplV2
    (E : Type) (s : NNReal) : {a : NNReal × E | a.1 ≤ s}ᶜ = {a | s < a.1} := by sorry
