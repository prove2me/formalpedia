-- Prove2me | Theorems.hex_c0.hex_5d.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_of_isAlgClosed
-- name    : Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_of_isAlgClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:50.650919+00:00
-- url     : https://prove2.me/theorems/c05d4144-3a0f-5916-857f-aa2d02de7450
-- title:
--   Spinor: spin Special Orthogonal Representation Finite Dimensional covering dual Prod Line of is Alg Closed
-- statement:
--   Over an algebraically closed field, the split hyperbolic line carries the full double-cover
--   package: surjectivity onto `SO(1,1)` and kernel `{±1}`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L288-L297
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L288-L297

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

theorem Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_of_isAlgClosed :
    Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional
      (Q := QuadraticForm.dualProd K K)) ∧
      ∀ x : spinGroup (QuadraticForm.dualProd K K),
        spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K K) x = 1 ↔
          (x : CliffordAlgebra (QuadraticForm.dualProd K K)) = 1 ∨
            (x : CliffordAlgebra (QuadraticForm.dualProd K K)) = -1 := by sorry
