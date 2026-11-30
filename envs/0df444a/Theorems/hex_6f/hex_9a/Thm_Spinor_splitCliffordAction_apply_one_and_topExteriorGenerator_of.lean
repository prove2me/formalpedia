-- Prove2me | Theorems.hex_6f.hex_9a.Thm_Spinor_splitCliffordAction_apply_one_and_topExteriorGenerator_of
-- name    : Spinor.splitCliffordAction_apply_one_and_topExteriorGenerator_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:52.485944+00:00
-- url     : https://prove2.me/theorems/6f9acb1f-a897-532a-abd5-f173785e70b9
-- title:
--   Spinor: split Clifford Action apply one and top Exterior Generator of
-- statement:
--   For a Levi spin lift, the same scalar controls the action on the bottom and top exterior
--   lines, and the top-line eigenvalue differs by `det g`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1059-L1092
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1059-L1092

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}

theorem Spinor.splitCliffordAction_apply_one_and_topExteriorGenerator_of
    {W : Submodule K V} [FiniteDimensional K W]
    (s : spinGroup (QuadraticForm.dualProd K W)) (g : W ≃ₗ[K] W)
    (hs : spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W) s =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) g) :
    ∃ c : K,
      splitCliffordAction (K := K) W (s : CliffordAlgebra (QuadraticForm.dualProd K W)) 1 =
        c • (1 : IsotropicExteriorModel (K := K) W) ∧
      splitCliffordAction (K := K) W (s : CliffordAlgebra (QuadraticForm.dualProd K W))
          (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W)) =
        (c * ↑(LinearEquiv.det g)) •
          ExteriorAlgebra.topExteriorGenerator (K := K) (M := W) := by sorry
