-- Prove2me | Theorems.hex_c3.hex_57.Thm_Kyprianou_Ch06_finiteReversalExtremumIndices
-- name    : Kyprianou.Ch06.finiteReversalExtremumIndices
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:18:14.34215+00:00
-- url     : https://prove2.me/theorems/c3576259-bc09-5aa7-a9fa-53a1b07f7386
-- title:
--   Finite reversed walk extremum indices
-- statement:
--   Time reversal exchanges first maxima with last minima and last maxima with first minima, reflecting their indices about the terminal time.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii), solution p. 335

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
open Set
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteReversalExtremumIndices (S : Nat → Real) (n : Nat) :
    let T : Nat → Real := fun j => S n - S (n-j)
    let I := {j : Nat | j ≤ n ∧ S j = sSup (S '' {i : Nat | i ≤ n})}
    let J := {j : Nat | j ≤ n ∧ T j = sInf (T '' {i : Nat | i ≤ n})}
    sInf I ≤ n ∧ sSup I ≤ n ∧ sInf J ≤ n ∧ sSup J ≤ n ∧
      sSup J = n - sInf I ∧ sInf J = n - sSup I := by
  sorry
end Kyprianou.Ch06
