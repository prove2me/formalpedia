-- Prove2me | Theorems.hex_8d.hex_eb.Thm_Spinor_transvection_mul_transvection_eq_transvection_add
-- name    : Spinor.transvection_mul_transvection_eq_transvection_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:58.36149+00:00
-- url     : https://prove2.me/theorems/8debc203-2675-5813-86a4-65074f031bff
-- title:
--   Spinor: transvection mul transvection eq transvection add
-- statement:
--   Transvections along a fixed split line form an additive subgroup on their dual parameters.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2265-L2272
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2265-L2272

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

theorem Spinor.transvection_mul_transvection_eq_transvection_add
    (δ η : Module.Dual K W) (w : W) (hδ : δ w = 0) (hη : η w = 0) :
    LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ) *
        LinearEquiv.transvection (f := -η) (v := w) (by simpa using hη) =
      LinearEquiv.transvection (f := -(δ + η)) (v := w) (by simpa [hδ, hη]) := by sorry
