-- Prove2me | Theorems.hex_b2.hex_f5.Thm_Spinor_finrank_isotropicExteriorModel
-- name    : Spinor.finrank_isotropicExteriorModel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:05.93599+00:00
-- url     : https://prove2.me/theorems/b2f5077b-45b8-5cd4-a2ee-aa3defae2a96
-- title:
--   Spinor: finrank isotropic Exterior Model
-- statement:
--   The Spinor construction uses the finrank isotropic Exterior Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2471-L2473
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2471-L2473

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
variable [FiniteDimensional K V]

theorem Spinor.finrank_isotropicExteriorModel (W : Submodule K V) :
    Module.finrank K (IsotropicExteriorModel (K := K) W) = 2 ^ Module.finrank K W := by sorry
