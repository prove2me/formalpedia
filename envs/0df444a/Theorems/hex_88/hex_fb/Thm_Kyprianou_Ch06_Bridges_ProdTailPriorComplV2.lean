-- Prove2me | Theorems.hex_88.hex_fb.Thm_Kyprianou_Ch06_Bridges_ProdTailPriorComplV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailPriorComplV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:29:36.15229+00:00
-- url     : https://prove2.me/theorems/88fbb626-052e-4857-b2f9-096dbd5b13be
-- title:
--   Tail complement equals prior
-- statement:
--   Complement of strict tail labels is exactly the prior; twin duality supporting prior/tail partition in strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: prior/tail duality.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailPriorComplV2
    (E : Type) (s : NNReal) : {a : NNReal × E | s < a.1}ᶜ = {a | a.1 ≤ s} := by sorry
