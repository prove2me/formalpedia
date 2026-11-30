-- Prove2me | Theorems.hex_b8.hex_1d.Thm_Spinor_basisScalingLinearEquiv_update_eq_lineScalingLinearEquiv
-- name    : Spinor.basisScalingLinearEquiv_update_eq_lineScalingLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:09.634582+00:00
-- url     : https://prove2.me/theorems/b81d7d02-11c8-58be-8da8-4f4365a8f813
-- title:
--   Spinor: basis Scaling Linear Equiv update eq line Scaling Linear Equiv
-- statement:
--   The Spinor construction uses the basis Scaling Linear Equiv update eq line Scaling Linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2798-L2817
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2798-L2817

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

theorem Spinor.basisScalingLinearEquiv_update_eq_lineScalingLinearEquiv
    (b : Module.Basis ι K W) (i : ι) (a : Kˣ) :
    basisScalingLinearEquiv (K := K) (W := W) b (Function.update (1 : ι → Kˣ) i a) =
      lineScalingLinearEquiv (f := b.coord i) (w := b i)
        (by simp [Module.Basis.coord_apply]) a := by sorry
