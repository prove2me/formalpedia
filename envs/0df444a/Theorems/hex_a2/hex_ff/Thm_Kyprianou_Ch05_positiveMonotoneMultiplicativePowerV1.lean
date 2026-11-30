-- Prove2me | Theorems.hex_a2.hex_ff.Thm_Kyprianou_Ch05_positiveMonotoneMultiplicativePowerV1
-- name    : Kyprianou.Ch05.positiveMonotoneMultiplicativePowerV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:03:16.97057+00:00
-- url     : https://prove2.me/theorems/a2ffe43f-2c41-4269-8cff-1fc097caface
-- title:
--   Positive monotone multiplicative functions bounded above by the identity are powers
-- statement:
--   Positive monotone multiplicative functions bounded above by the identity are powers
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveMonotoneMultiplicativePowerV1 (g : Real → Real) (hp : ∀ x, 0 < x → 0 < g x)
    (hm : MonotoneOn g (Ioi 0))
    (hmul : ∀ x y, 0 < x → 0 < y → g (x*y) = g x*g y)
    (hb : ∀ x, 1 ≤ x → g x ≤ x) :
    ∃ alpha ∈ Icc (0 : Real) 1, ∀ x, 0 < x → g x = x^alpha := by sorry
