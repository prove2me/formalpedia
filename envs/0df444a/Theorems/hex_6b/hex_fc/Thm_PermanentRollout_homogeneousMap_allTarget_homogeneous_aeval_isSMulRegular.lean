-- Prove2me | Theorems.hex_6b.hex_fc.Thm_PermanentRollout_homogeneousMap_allTarget_homogeneous_aeval_isSMulRegular
-- name    : PermanentRollout.homogeneousMap_allTarget_homogeneous_aeval_isSMulRegular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:36.286012+00:00
-- url     : https://prove2.me/theorems/6bfcbfca-7388-4c81-ba34-199a7992a888
-- title:
--   PermanentRollout.homogeneousMap_allTarget_homogeneous_aeval_isSMulRegular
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
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Pointwise BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.homogeneousMap_allTarget_homogeneous_aeval_isSMulRegular
    {ι : Type*}
    (I : Ideal (MvPolynomial ι ℂ))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι ℂ))
    (t : MvPolynomial ι ℂ)
    (ht : t.IsHomogeneous 1)
    (htregular : IsSMulRegular (MvPolynomial ι ℂ ⧸ I) t)
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    IsSMulRegular (MvPolynomial ι ℂ ⧸ I)
      (Polynomial.aeval t p) := by sorry
