-- Prove2me | Theorems.hex_72.hex_50.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_iff_square_surjective
-- name    : Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_iff_square_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:47.121358+00:00
-- url     : https://prove2.me/theorems/7250ba33-fe5c-5222-b50d-677120b465a3
-- title:
--   Spinor: spin Special Orthogonal Representation Finite Dimensional covering dual Prod Line iff square surjective
-- statement:
--   On the split hyperbolic line, the double-cover package is available exactly over fields whose
--   unit group is square-surjective. The kernel statement is unconditional; square-surjectivity is
--   precisely the extra condition needed for surjectivity onto `SO(1,1)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L242-L258
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L242-L258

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

theorem Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_iff_square_surjective :
    (Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional
      (Q := QuadraticForm.dualProd K K)) ∧
      ∀ x : spinGroup (QuadraticForm.dualProd K K),
        spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K K) x = 1 ↔
          (x : CliffordAlgebra (QuadraticForm.dualProd K K)) = 1 ∨
            (x : CliffordAlgebra (QuadraticForm.dualProd K K)) = -1) ↔
      Function.Surjective (powMonoidHom (α := Kˣ) 2) := by sorry
