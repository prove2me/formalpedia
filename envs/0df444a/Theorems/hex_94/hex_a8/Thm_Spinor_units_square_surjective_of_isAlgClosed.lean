-- Prove2me | Theorems.hex_94.hex_a8.Thm_Spinor_units_square_surjective_of_isAlgClosed
-- name    : Spinor.units_square_surjective_of_isAlgClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:47.976438+00:00
-- url     : https://prove2.me/theorems/94a8eaa9-94a5-5d2c-b64a-2c663275300b
-- title:
--   Spinor: units square surjective of is Alg Closed
-- statement:
--   Over an algebraically closed field, every unit is a square.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L266-L277
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L266-L277

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
variable [IsAlgClosed K]
omit [Invertible (2 : K)]

theorem Spinor.units_square_surjective_of_isAlgClosed :
    Function.Surjective (powMonoidHom (α := Kˣ) 2) := by sorry
