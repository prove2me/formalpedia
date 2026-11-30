-- Prove2me | Theorems.hex_cb.hex_9f.Thm_Spinor_exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_isAlgClosed
-- name    : Spinor.exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_isAlgClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:53.59912+00:00
-- url     : https://prove2.me/theorems/cb9fdd7c-bb46-52b0-aa43-b300526bd4e0
-- title:
--   Spinor: exists linear Equiv Clifford Unit eq smul exterior Map of is Alg Closed
-- statement:
--   Over an algebraically closed field, every finite-basis Levi automorphism admits an explicit
--   even unitary Clifford lift whose split action is a normalized exterior action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L301-L316
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L301-L316

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
variable [IsAlgClosed K]

theorem Spinor.exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_isAlgClosed
    [FiniteDimensional K V] {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) :
    ∃ (u : Kˣ) (x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ),
      LinearEquiv.det e = u ^ 2 ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (-(1 / (u : K) : K)) •
          (ExteriorAlgebra.map ((e : W →ₗ[K] W))).toLinearMap := by sorry
