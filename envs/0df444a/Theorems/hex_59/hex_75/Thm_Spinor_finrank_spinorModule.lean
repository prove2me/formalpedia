-- Prove2me | Theorems.hex_59.hex_75.Thm_Spinor_finrank_spinorModule
-- name    : Spinor.finrank_spinorModule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:22.447927+00:00
-- url     : https://prove2.me/theorems/5975df42-526b-5ba3-812e-4cd3d11abb4a
-- title:
--   Spinor: finrank spinor Module
-- statement:
--   The Spinor construction uses the finrank spinor Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L248-L250
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L248-L250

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

theorem Spinor.finrank_spinorModule (Q : QuadraticForm K V) :
    Module.finrank K (SpinorModule (R := K) (M := V) Q) = 2 ^ Module.finrank K V := by sorry
