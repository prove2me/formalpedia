-- Prove2me | Theorems.hex_b6.hex_5d.Thm_Kyprianou_Ch05_passageExponentialPrimitiveV1
-- name    : Kyprianou.Ch05.passageExponentialPrimitiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:59:55.158397+00:00
-- url     : https://prove2.me/theorems/b65d10d3-fa7e-4030-bd83-963a729a87da
-- title:
--   Exponential primitive for unequal passage parameters
-- statement:
--   Integrate the exponential over a finite interval with unequal real transform parameters, in either ordering.
-- source:
--   Kyprianou (2006), Exercise 5.5; supporting lemma

import Mathlib
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch05.passageExponentialPrimitiveV1 (q beta z : ℝ) (h : q ≠ beta) :
    (∫ x in (0 : ℝ)..z, Real.exp ((beta - q) * x)) =
      (1 - Real.exp ((beta - q) * z)) / (q - beta) := by sorry
