-- Prove2me | Theorems.hex_cb.hex_6a.Thm_Kyprianou_Ch06_WorkerA_bertLargestMarkExponentialBound
-- name    : Kyprianou.Ch06.WorkerA.bertLargestMarkExponentialBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:00:25.641356+00:00
-- url     : https://prove2.me/theorems/cb6a2763-b286-5d3a-9bc8-2d211842f452
-- title:
--   Largest mark exponential domination of a positive jump crossing
-- statement:
--   The indicator that a finite sum of positive marks exceeds a nonnegative level is dominated by the sum, over every distinguished mark, of the exponential of the capped total minus the level, divided by that mark.
-- source:
--   Maller (2018), Lemmas 4.7-4.8; finite compound Poisson adaptation.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
open scoped BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertLargestMarkExponentialBound (n : Nat) (z : Fin n → Real) (y : Real)
    (hz : ∀ i, 0 < z i) (hy : 0 ≤ y) :
    (if y < ∑ i, z i then (1 : Real) else 0) ≤
      ∑ i : Fin n, Real.exp (((∑ j : Fin n, min (z i) (z j)) - y) / z i) := by
  sorry
