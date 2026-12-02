-- Prove2me | Theorems.hex_6b.hex_96.Thm_Kyprianou_Ch06_Bridges_ProdTailShiftImagePosEqV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailShiftImagePosEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:22:12.825769+00:00
-- url     : https://prove2.me/theorems/6b96103d-fc25-51ff-9b02-55f1ce481305
-- title:
--   Shifted tail image equals positive labels
-- statement:
--   Shifting tail labels down by s gives exactly the positive labels; equality combining both inclusions for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: shifted tail range equality.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailShiftImagePosEqV2
    (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} = {b : NNReal × E | 0 < b.1} := by sorry
