-- Prove2me | Theorems.hex_63.hex_87.Thm_Kyprianou_Ch05_passageStrictClockAfterV1
-- name    : Kyprianou.Ch05.passageStrictClockAfterV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:59:52.939811+00:00
-- url     : https://prove2.me/theorems/638768c1-1584-49cb-ba67-0d571e6a20e7
-- title:
--   Strict crossing persists after finite infimum
-- statement:
--   A monotone path strictly exceeds a level at every time strictly greater than the infimum of its positive crossing times.
-- source:
--   Kyprianou (2006), Exercise 5.5; supporting lemma

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.passageStrictClockAfterV1 (f : NNReal → ℝ) (hf : Monotone f) (x : ℝ)
    (t : NNReal) (ht : (sInf ((fun s : NNReal => (s : WithTop NNReal)) ''
      {s : NNReal | 0 < s ∧ x < f s})) < (t : WithTop NNReal)) : x < f t := by sorry
