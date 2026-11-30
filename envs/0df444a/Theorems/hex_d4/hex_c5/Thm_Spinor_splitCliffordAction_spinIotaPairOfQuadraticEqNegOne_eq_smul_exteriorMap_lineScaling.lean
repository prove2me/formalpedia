-- Prove2me | Theorems.hex_d4.hex_c5.Thm_Spinor_splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_eq_smul_exteriorMap_lineScaling
-- name    : Spinor.splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_eq_smul_exteriorMap_lineScaling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:11.500177+00:00
-- url     : https://prove2.me/theorems/d4c517b4-68c3-5c9d-a5a8-b499f0c4b105
-- title:
--   Spinor: split Clifford Action spin Iota Pair Of Quadratic Eq Neg One eq smul exterior Map line Scaling
-- statement:
--   The explicit two-reflection lift of a chosen-line square scaling acts exactly as the natural
--   exterior action, normalized by the scalar `-(b / a)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2228-L2282
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2228-L2282

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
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

theorem Spinor.splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_eq_smul_exteriorMap_lineScaling
    {W : Submodule K V} [FiniteDimensional K W]
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (a b : Kˣ) :
    splitCliffordAction (K := K) W
        (((spinIotaPairOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
            (-(((a : K)⁻¹) • f), (a : K) • w)
            (-(((b : K)⁻¹) • f), (b : K) • w)
            (by simp [QuadraticForm.dualProd, hf])
            (by simp [QuadraticForm.dualProd, hf]) : spinGroup (QuadraticForm.dualProd K W)) :
          CliffordAlgebra (QuadraticForm.dualProd K W))) =
      (-(b / a : K)) •
        (ExteriorAlgebra.map
          ((lineScalingLinearEquiv (f := f) (w := w) hf ((a / b) ^ 2)) : W →ₗ[K] W)).toLinearMap := by sorry
