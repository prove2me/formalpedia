-- Prove2me | Theorems.hex_8e.hex_44.Thm_Kyprianou_Ch06_Bridges_ProdTailShiftImagePosReverseV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailShiftImagePosReverseV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:20:29.670744+00:00
-- url     : https://prove2.me/theorems/8e44edb7-f525-5c53-b847-dab72674dab3
-- title:
--   Shifted tail image covers positive labels
-- statement:
--   Every positive label is hit by shifting a tail label down by s; reverse inclusion for tail image positivity, supporting strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: shifted tail surjectivity onto positive labels.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailShiftImagePosReverseV2
    (E : Type) (s : NNReal) :
    {b : NNReal × E | 0 < b.1} ⊆ Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} := by sorry
