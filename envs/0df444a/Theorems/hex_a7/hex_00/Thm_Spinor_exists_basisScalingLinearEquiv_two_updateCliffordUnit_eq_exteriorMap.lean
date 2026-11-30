-- Prove2me | Theorems.hex_a7.hex_00.Thm_Spinor_exists_basisScalingLinearEquiv_two_updateCliffordUnit_eq_exteriorMap
-- name    : Spinor.exists_basisScalingLinearEquiv_two_updateCliffordUnit_eq_exteriorMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:05.513941+00:00
-- url     : https://prove2.me/theorems/a700ce64-2106-58c9-9306-56653b20db49
-- title:
--   Spinor: exists basis Scaling Linear Equiv two update Clifford Unit eq exterior Map
-- statement:
--   The canonical determinant-one `2 × 2` basis scaling block admits an explicit even unitary
--   Clifford lift whose split action is exactly the natural exterior action of the block.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1874-L1982
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1874-L1982

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
omit [FiniteDimensional K V]

theorem Spinor.exists_basisScalingLinearEquiv_two_updateCliffordUnit_eq_exteriorMap
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) {i j : ι} (hij : i ≠ j) (a : Kˣ) :
    ∃ x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ,
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (ExteriorAlgebra.map
          ((basisScalingLinearEquiv (K := K) (W := W) b
              (Function.update (Function.update (fun _ => (1 : Kˣ)) i a) j a⁻¹) :
              W ≃ₗ[K] W) : W →ₗ[K] W)).toLinearMap := by sorry
