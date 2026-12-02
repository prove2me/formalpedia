-- Prove2me | Theorems.hex_c9.hex_b2.Thm_Kyprianou_Ch06_Bridges_ProdTailInterImageSubsetV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailInterImageSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:44:29.050471+00:00
-- url     : https://prove2.me/theorems/c9b2c17a-ee47-5dd1-88c6-91d7fdffcbc3
-- title:
--   Tail image of an intersection stays in the positive image
-- statement:
--   Restricting to a subcollection before shifting cannot leave the full shifted tail image; monotonicity supporting prior-tail decomposition counting.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: image monotonicity.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailInterImageSubsetV2
    (E : Type) (s : NNReal) (A : Set (NNReal × E)) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) (A ∩ {a | s < a.1}) ⊆ Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} := by sorry
