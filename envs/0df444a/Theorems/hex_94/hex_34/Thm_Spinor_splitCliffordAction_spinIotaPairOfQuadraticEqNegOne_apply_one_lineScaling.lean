-- Prove2me | Theorems.hex_94.hex_34.Thm_Spinor_splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_apply_one_lineScaling
-- name    : Spinor.splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_apply_one_lineScaling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:09.693258+00:00
-- url     : https://prove2.me/theorems/94343250-7a53-5977-a74b-4b2a832e9472
-- title:
--   Spinor: split Clifford Action spin Iota Pair Of Quadratic Eq Neg One apply one line Scaling
-- statement:
--   On the split exterior model, the explicit two-reflection lift of a chosen-line square scaling
--   acts on the vacuum vector by the normalized scalar `-(b / a)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2170-L2224
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2170-L2224

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
omit [FiniteDimensional K V]

theorem Spinor.splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_apply_one_lineScaling
    {W : Submodule K V} [FiniteDimensional K W]
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (a b : Kˣ) :
    splitCliffordAction (K := K) W
        (((spinIotaPairOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
            (-(((a : K)⁻¹) • f), (a : K) • w)
            (-(((b : K)⁻¹) • f), (b : K) • w)
            (by simp [QuadraticForm.dualProd, hf])
            (by simp [QuadraticForm.dualProd, hf]) : spinGroup (QuadraticForm.dualProd K W)) :
          CliffordAlgebra (QuadraticForm.dualProd K W))) 1 =
      (-(b / a : K)) • (1 : IsotropicExteriorModel (K := K) W) := by sorry
