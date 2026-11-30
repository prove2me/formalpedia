-- Prove2me | Theorems.hex_5c.hex_aa.Thm_Spinor_dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_isAlgClosed
-- name    : Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_isAlgClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:53.901366+00:00
-- url     : https://prove2.me/theorems/5caabd85-dc3f-5cb5-b05d-9248e5df1940
-- title:
--   Spinor: dual Prod Special Orthogonal Of Linear Equiv mem spin range of is Alg Closed
-- statement:
--   Over an algebraically closed field, every finite-basis split-Levi element lies in the spin
--   image because every determinant is a square.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L323-L329
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L323-L329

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
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_isAlgClosed
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) :
    dualProdSpecialOrthogonalOfLinearEquiv e ∈
      (spinSpecialOrthogonalRepresentationFiniteDimensional
        (Q := QuadraticForm.dualProd K W)).range := by sorry
