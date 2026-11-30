-- Prove2me | Theorems.hex_56.hex_b4.Thm_Spinor_splitCliffordAction_topExteriorCoeff_of_spinSpecialOrthogonalRepresentation_eq
-- name    : Spinor.splitCliffordAction_topExteriorCoeff_of_spinSpecialOrthogonalRepresentation_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:46.131426+00:00
-- url     : https://prove2.me/theorems/56b4282f-2d5a-583a-b031-2f0e7cf78432
-- title:
--   Spinor: split Clifford Action top Exterior Coeff of spin Special Orthogonal Representation eq
-- statement:
--   Applying the basis-fixed top exterior coefficient to the previous theorem records the
--   determinant factor as an equality in the base field. This is a first formal invariant toward the
--   reverse square-determinant direction for Levi spin-image elements.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1097-L1115
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1097-L1115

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

theorem Spinor.splitCliffordAction_topExteriorCoeff_of_spinSpecialOrthogonalRepresentation_eq
    {W : Submodule K V} [FiniteDimensional K W]
    (s : spinGroup (QuadraticForm.dualProd K W)) (g : W ≃ₗ[K] W)
    (hs : spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W) s =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) g) :
    ∃ c : K,
      splitCliffordAction (K := K) W (s : CliffordAlgebra (QuadraticForm.dualProd K W)) 1 =
        c • (1 : IsotropicExteriorModel (K := K) W) ∧
      ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
        (splitCliffordAction (K := K) W (s : CliffordAlgebra (QuadraticForm.dualProd K W))
          (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))) =
        c * ↑(LinearEquiv.det g) := by sorry
