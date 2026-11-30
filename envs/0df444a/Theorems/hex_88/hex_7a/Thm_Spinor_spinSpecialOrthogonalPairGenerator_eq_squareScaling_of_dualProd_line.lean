-- Prove2me | Theorems.hex_88.hex_7a.Thm_Spinor_spinSpecialOrthogonalPairGenerator_eq_squareScaling_of_dualProd_line
-- name    : Spinor.spinSpecialOrthogonalPairGenerator_eq_squareScaling_of_dualProd_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:38.866963+00:00
-- url     : https://prove2.me/theorems/887ac00b-35db-5d50-8a4d-8ea7b9661cb0
-- title:
--   Spinor: spin Special Orthogonal Pair Generator eq square Scaling of dual Prod line
-- statement:
--   Every split line pair generator belongs to the square-scaling family.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3881-L3914
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3881-L3914

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K] [Invertible (2 : K)]

theorem Spinor.spinSpecialOrthogonalPairGenerator_eq_squareScaling_of_dualProd_line
    {d₁ d₂ : Module.Dual K K} {u₁ u₂ : K}
    (h₁ : QuadraticForm.dualProd K K (d₁, u₁) = -1)
    (h₂ : QuadraticForm.dualProd K K (d₂, u₂) = -1) :
    ∃ t : Kˣ,
      spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K K)
          (d₁, u₁) (d₂, u₂) h₁ h₂ =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K)
          (LinearEquiv.smulOfUnit (t ^ 2)) := by sorry
