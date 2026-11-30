-- Prove2me | Theorems.hex_75.hex_a6.Thm_Spinor_eq_algebraMap_repr_empty_of_forall_basisContraction_eq_zero
-- name    : Spinor.eq_algebraMap_repr_empty_of_forall_basisContraction_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:02.399061+00:00
-- url     : https://prove2.me/theorems/75a69167-730e-5ab4-a5fe-277380bf3546
-- title:
--   Spinor: eq algebra Map repr empty of forall basis Contraction eq zero
-- statement:
--   The Spinor construction uses the eq algebra Map repr empty of forall basis Contraction eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1178-L1223
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1178-L1223

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {I : Type*} [LinearOrder I]

theorem Spinor.eq_algebraMap_repr_empty_of_forall_basisContraction_eq_zero
    {W : Submodule K V} [Fintype I] (b : Module.Basis I K W)
    {x : IsotropicExteriorModel (K := K) W}
    (hx : ∀ i, contractionAction (K := K) W (b.coord i) x = 0) :
    x = algebraMap K _ ((b.ExteriorAlgebra.repr x) ∅) := by sorry
