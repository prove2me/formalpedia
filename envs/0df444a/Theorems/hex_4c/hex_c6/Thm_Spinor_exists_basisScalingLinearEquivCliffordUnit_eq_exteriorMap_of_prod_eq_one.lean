-- Prove2me | Theorems.hex_4c.hex_c6.Thm_Spinor_exists_basisScalingLinearEquivCliffordUnit_eq_exteriorMap_of_prod_eq_one
-- name    : Spinor.exists_basisScalingLinearEquivCliffordUnit_eq_exteriorMap_of_prod_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:07.956481+00:00
-- url     : https://prove2.me/theorems/4cc68cae-44f4-57c9-aabd-41d9f7603fab
-- title:
--   Spinor: exists basis Scaling Linear Equiv Clifford Unit eq exterior Map of prod eq one
-- statement:
--   A determinant-one basis scaling admits an explicit even unitary Clifford lift whose split
--   action is exactly the natural exterior action of the scaling.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2032-L2165
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2032-L2165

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

theorem Spinor.exists_basisScalingLinearEquivCliffordUnit_eq_exteriorMap_of_prod_eq_one
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ)
    (hprod : (∏ j, t j) = 1) :
    ∃ x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ,
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (ExteriorAlgebra.map
          (((basisScalingLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) :
              W →ₗ[K] W))).toLinearMap := by sorry
