-- Prove2me | Theorems.hex_70.hex_45.Thm_PermanentFormulaLowerBound_eq_C_of_forall_pderiv_eq_zero
-- name    : PermanentFormulaLowerBound.eq_C_of_forall_pderiv_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:41.96597+00:00
-- url     : https://prove2.me/theorems/70456e9c-5a7b-4eae-99f5-4cf1643de3e4
-- title:
--   PermanentFormulaLowerBound.eq_C_of_forall_pderiv_eq_zero
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentFormulaLowerBound
universe u v w
open scoped BigOperators Kronecker Matrix IntermediateField.algebraAdjoinAdjoin
variable {ι : Type u} {κ : Type v} {F : Type w}

theorem PermanentFormulaLowerBound.eq_C_of_forall_pderiv_eq_zero [Field F] [CharZero F]
    (p : MvPolynomial ι F)
    (hp : ∀ i : ι, MvPolynomial.pderiv i p = 0) :
    p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by sorry
