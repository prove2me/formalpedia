-- Prove2me | Theorems.hex_b3.hex_cc.Thm_Spinor_splitCliffordAction_list_prod_unit_eq_exteriorMap_prod_of_forall
-- name    : Spinor.splitCliffordAction_list_prod_unit_eq_exteriorMap_prod_of_forall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:34.940413+00:00
-- url     : https://prove2.me/theorems/b3cc9e28-d6e6-532a-8d54-d4907739984b
-- title:
--   Spinor: split Clifford Action list prod unit eq exterior Map prod of forall
-- statement:
--   A product of basis-transvection Clifford units acts exactly as the natural exterior action of
--   the corresponding product of basis transvections.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1790-L1830
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1790-L1830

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

theorem Spinor.splitCliffordAction_list_prod_unit_eq_exteriorMap_prod_of_forall
    {α : Type*} {W : Submodule K V} [FiniteDimensional K W]
    (L : List α)
    (x : α → (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ)
    (e : α → W ≃ₗ[K] W)
    (hx : ∀ a,
      splitCliffordAction (K := K) W
          ((x a : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
            CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (ExteriorAlgebra.map ((e a : W →ₗ[K] W))).toLinearMap) :
    splitCliffordAction (K := K) W
        ((((L.map x).prod : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
          CliffordAlgebra (QuadraticForm.dualProd K W))) =
      (ExteriorAlgebra.map
        ((((L.map e).prod : W ≃ₗ[K] W) : W →ₗ[K] W))).toLinearMap := by sorry
