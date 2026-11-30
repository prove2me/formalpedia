-- Prove2me | Theorems.hex_d2.hex_e0.Thm_Kyprianou_Ch05_monotoneAdditiveLinearV1
-- name    : Kyprianou.Ch05.monotoneAdditiveLinearV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:02:56.149797+00:00
-- url     : https://prove2.me/theorems/d2e0aade-f0b7-40d2-93f0-bdad2a169c28
-- title:
--   A monotone additive real function is linear
-- statement:
--   A monotone additive real function is linear
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.monotoneAdditiveLinearV1 (f : Real → Real) (ha : ∀ x y, f (x+y) = f x+f y)
    (hm : Monotone f) : ∀ x, f x = x*f 1 := by sorry
