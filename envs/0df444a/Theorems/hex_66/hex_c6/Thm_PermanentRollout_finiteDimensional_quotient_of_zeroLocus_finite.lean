-- Prove2me | Theorems.hex_66.hex_c6.Thm_PermanentRollout_finiteDimensional_quotient_of_zeroLocus_finite
-- name    : PermanentRollout.finiteDimensional_quotient_of_zeroLocus_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.782607+00:00
-- url     : https://prove2.me/theorems/66c6d7e2-6828-47b1-86f2-40be3f38139f
-- title:
--   PermanentRollout.finiteDimensional_quotient_of_zeroLocus_finite
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators Topology Pointwise
open Filter Asymptotics
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.finiteDimensional_quotient_of_zeroLocus_finite
    {ι : Type*} [Finite ι]
    (I : Ideal (MvPolynomial ι ℂ))
    (hfinite : (MvPolynomial.zeroLocus ℂ I).Finite) :
    Module.Finite ℂ (MvPolynomial ι ℂ ⧸ I) := by sorry
