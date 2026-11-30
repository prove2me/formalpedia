-- Prove2me | Theorems.hex_58.hex_89.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_covering_of_pairGeneratorClosure_eq_top
-- name    : Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_of_pairGeneratorClosure_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:48.023803+00:00
-- url     : https://prove2.me/theorems/58895354-4e23-5679-96e7-e3f58cca57ea
-- title:
--   Spinor: spin Special Orthogonal Representation Finite Dimensional covering of pair Generator Closure eq top
-- statement:
--   Once the canonical pair generators span `SO(V,Q)`, the factored ambient spin map is
--   surjective and its kernel is exactly `±1`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L186-L198
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L186-L198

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

theorem Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_of_pairGeneratorClosure_eq_top
    [FiniteDimensional K V] (hQ : Q.Nondegenerate)
    (hgen : Subgroup.closure (spinSpecialOrthogonalPairGeneratorSet (Q := Q)) = ⊤) :
    Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q)) ∧
      ∀ x : spinGroup Q,
        spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q) x = 1 ↔
          (x : CliffordAlgebra Q) = 1 ∨ (x : CliffordAlgebra Q) = -1 := by sorry
