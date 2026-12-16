-- Prove2me | Theorems.hex_d4.hex_51.Thm_ProductObservables_mul_hermitian_iff_commute
-- name    : ProductObservables.mul_hermitian_iff_commute
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T18:06:29.342731+00:00
-- url     : https://prove2.me/theorems/d451fde8-befc-53bd-964c-3884f511a2bb
-- title:
--   Product is an observable iff they commute
-- statement:
--   The product AB of two Hermitian matrices is Hermitian iff A and B commute. The key fact that the ordinary product of observables is an observable only when they commute (problem #012).
-- source:
--   https://assumptionsofphysics.org/problems/012-ProductOfObservables

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs

namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem mul_hermitian_iff_commute (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).IsHermitian ↔ A * B = B * A := by sorry
end ProductObservables
