-- Prove2me | Theorems.hex_ca.hex_5d.Thm_Kyprianou_Ch06_Bridges_ProdTailShiftInjOnTailV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailShiftInjOnTailV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:25:52.319711+00:00
-- url     : https://prove2.me/theorems/ca5db1f6-0c4a-5185-9f5d-a91be3021ee6
-- title:
--   Shift injective on tail set
-- statement:
--   The tail shift is injective on strict tail labels; generic-mark upgrade of the Nat version, supporting tail map interchange in strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: tail shift injectivity.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailShiftInjOnTailV2
    (E : Type) (s : NNReal) :
    Set.InjOn (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} := by sorry
