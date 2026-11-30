-- Prove2me | Theorems.hex_b4.hex_1d.Thm_Spinor_finrank_wittExteriorModel
-- name    : Spinor.finrank_wittExteriorModel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:18:09.921459+00:00
-- url     : https://prove2.me/theorems/b41d7ae3-5c08-53e4-88bc-5d8e96fb338d
-- title:
--   Spinor: finrank witt Exterior Model
-- statement:
--   The Spinor construction uses the finrank witt Exterior Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2475-L2477
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2475-L2477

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

theorem Spinor.finrank_wittExteriorModel (Q : QuadraticForm K V) :
    Module.finrank K (WittExteriorModel (K := K) Q) = 2 ^ Q.wittIndex := by sorry
