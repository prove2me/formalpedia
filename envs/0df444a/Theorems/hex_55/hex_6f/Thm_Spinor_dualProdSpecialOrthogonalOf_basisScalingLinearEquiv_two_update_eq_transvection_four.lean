-- Prove2me | Theorems.hex_55.hex_6f.Thm_Spinor_dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_eq_transvection_four
-- name    : Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_eq_transvection_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:04.859344+00:00
-- url     : https://prove2.me/theorems/556fc16a-0fef-587e-ade1-5d4c804d9722
-- title:
--   Spinor: dual Prod Special Orthogonal Of basis Scaling Linear Equiv two update eq transvection four
-- statement:
--   Transporting the canonical basis-diagonal `2 × 2` block to `SO(W* × W)` yields the matching
--   four-transvection factorization in the orthogonal action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3372-L3397
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3372-L3397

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

theorem Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_eq_transvection_four
    (b : Module.Basis ι K W) {i j : ι} (hij : i ≠ j) (a : Kˣ) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b
          (Function.update (Function.update (fun _ => (1 : Kˣ)) i a) j a⁻¹)) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord j)) (v := (((1 : K) - (a : K)) • b i))
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord i)) (v := ((-1 : K) • b j))
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord j)) (v := (((1 : K) - (a : K)⁻¹) • b i))
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(b.coord i)) (v := ((a : K) • b j))
          (by simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hij])) := by sorry
