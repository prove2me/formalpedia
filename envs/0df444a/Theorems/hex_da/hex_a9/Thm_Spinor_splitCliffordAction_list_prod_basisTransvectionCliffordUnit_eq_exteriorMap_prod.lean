-- Prove2me | Theorems.hex_da.hex_a9.Thm_Spinor_splitCliffordAction_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
-- name    : Spinor.splitCliffordAction_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:49.852927+00:00
-- url     : https://prove2.me/theorems/daa9c35e-ec90-5beb-8546-2453baa06f5e
-- title:
--   Spinor: split Clifford Action list prod basis Transvection Clifford Unit eq exterior Map prod
-- statement:
--   A product of basis-transvection Clifford units acts exactly as the natural exterior action of
--   the corresponding product of basis transvections.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1853-L1869
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1853-L1869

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

theorem Spinor.splitCliffordAction_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W]
    (b : Module.Basis ι K W) (L : List (Matrix.TransvectionStruct ι K)) :
    splitCliffordAction (K := K) W
        ((((L.map (basisTransvectionCliffordUnit (K := K) (W := W) b)).prod :
            (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
          CliffordAlgebra (QuadraticForm.dualProd K W))) =
      (ExteriorAlgebra.map
        ((((L.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod :
            W ≃ₗ[K] W) : W →ₗ[K] W))).toLinearMap := by sorry
