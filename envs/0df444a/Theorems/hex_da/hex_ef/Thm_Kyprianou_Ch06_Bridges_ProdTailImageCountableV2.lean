-- Prove2me | Theorems.hex_da.hex_ef.Thm_Kyprianou_Ch06_Bridges_ProdTailImageCountableV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailImageCountableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:42:35.782437+00:00
-- url     : https://prove2.me/theorems/daef478e-c0dc-534b-8804-b0487859dfb2
-- title:
--   Shifted tail image of a countable set is countable
-- statement:
--   Intersecting a countable marked set with the strict tail and shifting labels preserves countability; supports finite-long-mark and configuration counting for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: countable tail image.

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailImageCountableV2
    (E : Type) (s : NNReal) (A : Set (NNReal × E)) (hA : A.Countable) :
    (Set.image (fun a : NNReal × E => (a.1 - s, a.2)) (A ∩ {a | s < a.1})).Countable := by sorry
