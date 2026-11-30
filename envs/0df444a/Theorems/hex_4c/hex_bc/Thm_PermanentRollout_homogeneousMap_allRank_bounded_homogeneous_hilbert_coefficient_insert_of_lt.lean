-- Prove2me | Theorems.hex_4c.hex_bc.Thm_PermanentRollout_homogeneousMap_allRank_bounded_homogeneous_hilbert_coefficient_insert_of_lt
-- name    : PermanentRollout.homogeneousMap_allRank_bounded_homogeneous_hilbert_coefficient_insert_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:36.286012+00:00
-- url     : https://prove2.me/theorems/4cbcdd7c-5d41-4c76-ad94-961fd8a81943
-- title:
--   PermanentRollout.homogeneousMap_allRank_bounded_homogeneous_hilbert_coefficient_insert_of_lt
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped nonZeroDivisors Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
open scoped BigOperators
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
open scoped BigOperators
open scoped Pointwise BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Pointwise BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Pointwise BigOperators
open scoped BigOperators
open scoped Pointwise
open scoped BigOperators

theorem PermanentRollout.homogeneousMap_allRank_bounded_homogeneous_hilbert_coefficient_insert_of_lt
    (k e n : ℕ) (restricted : Finset (Fin k)) (j : Fin k)
    (hn : n < e) :
    homogeneousMapAllKBoundedHomogeneousHilbertCoefficient k e n
        (insert j restricted) =
      homogeneousMapAllKBoundedHomogeneousHilbertCoefficient k e n restricted := by sorry
