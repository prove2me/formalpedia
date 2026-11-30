-- Prove2me | Theorems.hex_94.hex_4b.Thm_Spinor_evenWittExterior_sup_oddWittExterior
-- name    : Spinor.evenWittExterior_sup_oddWittExterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:18:12.463133+00:00
-- url     : https://prove2.me/theorems/944b4527-87a2-5fe2-897d-e48235c52b7d
-- title:
--   Spinor: even Witt Exterior sup odd Witt Exterior
-- statement:
--   The Spinor construction uses the even Witt Exterior sup odd Witt Exterior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2483-L2485
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L2483-L2485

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

theorem Spinor.evenWittExterior_sup_oddWittExterior (Q : QuadraticForm K V) :
    evenWittExterior (K := K) Q ⊔ oddWittExterior (K := K) Q = ⊤ := by sorry
