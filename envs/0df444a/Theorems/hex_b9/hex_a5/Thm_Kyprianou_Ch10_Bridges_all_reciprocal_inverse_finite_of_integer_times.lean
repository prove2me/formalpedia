-- Prove2me | Theorems.hex_b9.hex_a5.Thm_Kyprianou_Ch10_Bridges_all_reciprocal_inverse_finite_of_integer_times
-- name    : Kyprianou.Ch10.Bridges.all_reciprocal_inverse_finite_of_integer_times
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:06:47.810492+00:00
-- url     : https://prove2.me/theorems/b9a56d56-1b35-5513-b9a3-9824e6ee2ef8
-- title:
--   Finite inverse clocks at integer levels imply simultaneous finiteness
-- statement:
--   Take the intersection of the countably many integer-level full events and bound every finite level by one of those integers.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.all_reciprocal_inverse_finite_of_integer_times
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : Ω → Time → Mass)
    (hFin : ∀ n : ℕ, ∀ᵐ w ∂P, Clock.inverse (A w) (((n : Time) + 1) : Mass) ≠ ⊤) :
    ∀ᵐ w ∂P, ∀ t : Time, Clock.inverse (A w) (t : Mass) ≠ ⊤ := by sorry
