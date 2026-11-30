-- Prove2me | Theorems.hex_60.hex_d2.Thm_Auto_aux_phiThreeBC_B_zero_bound
-- name    : Auto.aux_phiThreeBC.B_zero_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:53.093127+00:00
-- url     : https://prove2.me/theorems/60d24bed-4f70-4762-babf-271fc4152170
-- title:
--   aux phi Three BC: B zero bound
-- statement:
--   The aux phi Three BC construction uses the B zero bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2420-L2426
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2420-L2426

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeBC.B_zero_bound (b : windowBasedBumpFunctions) (k : ℤ) (x : ℝ) :
    ‖iteratedDeriv 0 (B b k) x‖ ≤ 1 := by sorry
