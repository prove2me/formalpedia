-- Prove2me | Theorems.hex_c5.hex_55.Thm_IntegerBoxSieve_sum_inv_sq_le_of_lt
-- name    : IntegerBoxSieve.sum_inv_sq_le_of_lt
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:57:54.068888+00:00
-- url     : https://prove2.me/theorems/c555dad8-a95b-5929-aa8f-df08771993bf
-- title:
--   A reciprocal-square tail bound
-- statement:
--   For a positive natural number B and a finite set S of naturals all exceeding B, the rational sum of 1/p² over p in S is at most 1/B.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/IntegerSieveProduct.lean#L16-L71

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace IntegerBoxSieve

/-- The tail of a finite sum of reciprocal squares is bounded by the
telescoping majorant `1 / ((n-1) * n)`. -/
theorem sum_inv_sq_le_of_lt (B : ℕ) (hB : 0 < B) (S : Finset ℕ)
    (hS : ∀ p ∈ S, B < p) :
    ∑ p ∈ S, (1 : ℚ)/(p : ℚ)^2 ≤ 1/(B : ℚ) := by sorry





end IntegerBoxSieve
