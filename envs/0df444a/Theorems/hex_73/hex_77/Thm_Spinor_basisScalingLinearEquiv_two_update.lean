-- Prove2me | Theorems.hex_73.hex_77.Thm_Spinor_basisScalingLinearEquiv_two_update
-- name    : Spinor.basisScalingLinearEquiv_two_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:03.955134+00:00
-- url     : https://prove2.me/theorems/7377c22d-56aa-5f4d-ae92-60bbbe99ed1d
-- title:
--   Spinor: basis Scaling Linear Equiv two update
-- statement:
--   A basis-diagonal block with entries `a` and `a⁻¹` on complementary basis lines is exactly the
--   product of the corresponding two line scalings.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2830-L2864
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2830-L2864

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
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]

theorem Spinor.basisScalingLinearEquiv_two_update
    (b : Module.Basis ι K W) {i j : ι} (hij : i ≠ j) (a : Kˣ) :
    basisScalingLinearEquiv (K := K) (W := W) b
        (Function.update (Function.update (fun _ => (1 : Kˣ)) i a) j a⁻¹) =
      lineScalingLinearEquiv (f := b.coord i) (w := b i)
          (by simp [Module.Basis.coord_apply]) a *
        lineScalingLinearEquiv (f := b.coord j) (w := b j)
          (by simp [Module.Basis.coord_apply]) a⁻¹ := by sorry
