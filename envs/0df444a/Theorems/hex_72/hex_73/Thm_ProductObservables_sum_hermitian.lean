-- Prove2me | Theorems.hex_72.hex_73.Thm_ProductObservables_sum_hermitian
-- name    : ProductObservables.sum_hermitian
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T18:05:42.673323+00:00
-- url     : https://prove2.me/theorems/7273e7b9-9630-503a-9373-5d1b15826ded
-- title:
--   Sum of observables is an observable
-- statement:
--   The sum of two Hermitian matrices (observables) is Hermitian. The straightforward construction of the sum of observables (problem #012).
-- source:
--   https://assumptionsofphysics.org/problems/012-ProductOfObservables

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs

namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem sum_hermitian (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + B).IsHermitian := by sorry
end ProductObservables
