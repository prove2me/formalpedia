-- Prove2me | Theorems.hex_77.hex_c8.Thm_Spinor_pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
-- name    : Spinor.pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:00:56.605722+00:00
-- url     : https://prove2.me/theorems/77c84cce-7939-5099-8a29-06ce94561aa1
-- title:
--   Spinor: pin Linear Representation apply iota of dual Prod neg dual eq one
-- statement:
--   On the split hyperbolic form `W* × W`, the reflection attached to a norm-`-1` vector
--   `(-f, w)` with `f(w) = 1` has an explicit coordinate formula.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1207-L1249
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1207-L1249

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
variable {K : Type*} [CommRing K]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable [Invertible (2 : K)]

theorem Spinor.pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
    (f : Module.Dual K W) (w : W) (hf : f w = 1)
    (d : Module.Dual K W) (u : W) :
    pinLinearRepresentation (Q := QuadraticForm.dualProd K W)
        (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W) (-f, w)
          (by simp [QuadraticForm.dualProd, hf]))
        (d, u) =
      (((d w - f u) : K) • f - d, -((d w - f u) : K) • w - u) := by sorry
