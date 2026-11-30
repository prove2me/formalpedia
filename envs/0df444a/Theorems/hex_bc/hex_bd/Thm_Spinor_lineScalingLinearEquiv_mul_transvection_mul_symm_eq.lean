-- Prove2me | Theorems.hex_bc.hex_bd.Thm_Spinor_lineScalingLinearEquiv_mul_transvection_mul_symm_eq
-- name    : Spinor.lineScalingLinearEquiv_mul_transvection_mul_symm_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:59.996698+00:00
-- url     : https://prove2.me/theorems/bcbdb790-999a-5ceb-a264-019428addc50
-- title:
--   Spinor: line Scaling Linear Equiv mul transvection mul symm eq
-- statement:
--   Conjugating a fixed-line transvection by a chosen line scaling rescales its dual parameter by
--   the same scalar.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2277-L2312
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2277-L2312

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
omit [Invertible (2 : K)]

theorem Spinor.lineScalingLinearEquiv_mul_transvection_mul_symm_eq
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ)
    (δ : Module.Dual K W) (hδ : δ w = 0) :
    lineScalingLinearEquiv (f := f) (w := w) hf t *
        LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ) *
        (lineScalingLinearEquiv (f := f) (w := w) hf t).symm =
      LinearEquiv.transvection (f := -(((t : K) • δ))) (v := w)
        (by simpa [smul_eq_mul] using hδ) := by sorry
