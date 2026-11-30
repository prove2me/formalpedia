-- Prove2me | Theorems.hex_6c.hex_2b.Thm_Spinor_pinLinearRepresentation_apply_iota_of_dualProd_scaled_neg_dual_eq_one
-- name    : Spinor.pinLinearRepresentation_apply_iota_of_dualProd_scaled_neg_dual_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:25.386022+00:00
-- url     : https://prove2.me/theorems/6c2b17ad-9e0f-5744-9f8b-6c4e68bffeee
-- title:
--   Spinor: pin Linear Representation apply iota of dual Prod scaled neg dual eq one
-- statement:
--   On a chosen split line inside `W* × W`, the reflection attached to
--   `(-c⁻¹ f, c w)` has an explicit coordinate formula.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3403-L3423
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3403-L3423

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

theorem Spinor.pinLinearRepresentation_apply_iota_of_dualProd_scaled_neg_dual_eq_one
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (c : Kˣ)
    (d : Module.Dual K W) (u : W) :
    pinLinearRepresentation (Q := QuadraticForm.dualProd K W)
        (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
          (-(((c : K)⁻¹) • f), (c : K) • w)
          (by simp [QuadraticForm.dualProd, hf]))
        (d, u) =
      (((d w - f u / ((c : K) ^ 2) : K) • f - d),
        -((((c : K) ^ 2) * d w - f u) : K) • w - u) := by sorry
