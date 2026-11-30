-- Prove2me | Theorems.hex_ab.hex_75.Thm_Spinor_splitCliffordAction_dualProdTransvectionCliffordUnit_eq_exteriorMap_transvection
-- name    : Spinor.splitCliffordAction_dualProdTransvectionCliffordUnit_eq_exteriorMap_transvection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:54.301143+00:00
-- url     : https://prove2.me/theorems/ab75d853-fc33-5009-a4ce-e10114b66c5c
-- title:
--   Spinor: split Clifford Action dual Prod Transvection Clifford Unit eq exterior Map transvection
-- statement:
--   The explicit hyperbolic transvection Clifford unit acts exactly as the corresponding linear
--   transvection on the split exterior model.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1720-L1761
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1720-L1761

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
omit [FiniteDimensional K V]

theorem Spinor.splitCliffordAction_dualProdTransvectionCliffordUnit_eq_exteriorMap_transvection
    {W : Submodule K V} [FiniteDimensional K W]
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0) :
    splitCliffordAction (K := K) W
        ((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
            (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
          CliffordAlgebra (QuadraticForm.dualProd K W)) =
      (ExteriorAlgebra.map
        ((LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)) : W →ₗ[K] W)).toLinearMap := by sorry
