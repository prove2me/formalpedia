-- Prove2me | Theorems.hex_86.hex_52.Thm_Kyprianou_Ch05_densityInfinityClampedDyadicBound
-- name    : Kyprianou.Ch05.densityInfinityClampedDyadicBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:45:48.665504+00:00
-- url     : https://prove2.me/theorems/86529de1-e5d5-44f3-88ba-8616ed386188
-- title:
--   An eventually decreasing density with a half-scale power bound admits reciprocal dyadic domination after clamping.
-- statement:
--   An eventually decreasing density with a half-scale power bound admits reciprocal dyadic domination after clamping.
-- source:
--   Kyprianou (2006), Chapter 5, monotone density theorem

import Mathlib
import Theorems.hex_3b.hex_9d.Thm_Kyprianou_Ch05_dyadicIncreasingPowerBound
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.densityInfinityClampedDyadicBound (u : Real → Real) (A q x y : Real)
    (hA : 0 < A) (hq : 0 ≤ q) (hx : A ≤ x)
    (hy : 0 < y) (hy1 : y ≤ 1)
    (hn : ∀ z : Real, A ≤ z → 0 ≤ u z)
    (hm : AntitoneOn u (Ici A))
    (hh : ∀ z : Real, 2*A ≤ z → u (z/2) ≤ (2:Real)^q*u z) :
    u (max A (x*y)) ≤ (2/y)^q*u x := by sorry
