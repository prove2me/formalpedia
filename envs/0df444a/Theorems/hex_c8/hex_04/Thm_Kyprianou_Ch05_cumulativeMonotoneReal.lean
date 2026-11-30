-- Prove2me | Theorems.hex_c8.hex_04.Thm_Kyprianou_Ch05_cumulativeMonotoneReal
-- name    : Kyprianou.Ch05.cumulativeMonotoneReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:44:02.026182+00:00
-- url     : https://prove2.me/theorems/c804f523-91d5-4380-a9a6-b5417d000537
-- title:
--   Finite cumulative masses define a nondecreasing real function
-- statement:
--   Finite cumulative masses define a nondecreasing real function
-- source:
--   Kyprianou (2006), Theorems 5.13–5.14, Abelian direction.

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.cumulativeMonotoneReal
    (U : Measure Real) (hf : ∀ x : Real, U (Icc 0 x) < ⊤) :
    Monotone (fun x : Real => (U (Icc 0 x)).toReal) := by sorry
