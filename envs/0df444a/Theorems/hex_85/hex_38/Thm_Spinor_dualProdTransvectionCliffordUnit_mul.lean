-- Prove2me | Theorems.hex_85.hex_38.Thm_Spinor_dualProdTransvectionCliffordUnit_mul
-- name    : Spinor.dualProdTransvectionCliffordUnit_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:04:05.597687+00:00
-- url     : https://prove2.me/theorems/8538ae28-e65e-5251-b397-41593a06c364
-- title:
--   Spinor: dual Prod Transvection Clifford Unit mul
-- statement:
--   On a fixed split line, the explicit Clifford lifts of hyperbolic transvections multiply by adding
--   their dual parameters.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2213-L2261
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2213-L2261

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

theorem Spinor.dualProdTransvectionCliffordUnit_mul
    (δ η : Module.Dual K W) (w : W) (hδ : δ w = 0) (hη : η w = 0) :
    dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ *
        dualProdTransvectionCliffordUnit (K := K) (W := W) η w hη =
      dualProdTransvectionCliffordUnit (K := K) (W := W) (δ + η) w (by simpa [hδ, hη]) := by sorry
