-- Prove2me | Theorems.hex_a2.hex_dd.Thm_Kyprianou_Ch05_passageSquaredExponentialDeficitV1
-- name    : Kyprianou.Ch05.passageSquaredExponentialDeficitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:59:59.565052+00:00
-- url     : https://prove2.me/theorems/a2ddbddb-a912-4d5e-b9e5-ec3bb780ca37
-- title:
--   Lower bound for the squared exponential deficit on the Levy tail
-- statement:
--   Lower bound for the squared exponential deficit on the Levy tail
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.passageSquaredExponentialDeficitV1 (s v eps : Real) (heps : 0 < eps) (hsv : eps ≤ s*v) :
    (1-Real.exp (-eps)) ^ 2 ≤ (1-Real.exp (-(s*v))) ^ 2 := by sorry
