-- Prove2me | Theorems.hex_8d.hex_e7.Thm_Kyprianou_Ch05_crossingJumpTimeUniqueV1
-- name    : Kyprianou.Ch05.crossingJumpTimeUniqueV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:56.795865+00:00
-- url     : https://prove2.me/theorems/8de772c4-691d-4cad-a32e-c7554226180c
-- title:
--   Unique strict crossing jump on an ordered path
-- statement:
--   Unique strict crossing jump on an ordered path. If one crossing is strictly earlier, its postlevel is at most the later prelevel, contradicting the crossing inequalities.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4, supporting lemmas.

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.crossingJumpTimeUniqueV1
    (Y Yleft : NNReal → Real)
    (hLeftBound : ∀ s t : NNReal, s < t → Y s ≤ Yleft t)
    (x : Real) (s t : NNReal)
    (hs : Yleft s ≤ x ∧ x < Y s)
    (ht : Yleft t ≤ x ∧ x < Y t) :
    s = t := by sorry
