-- Prove2me | Theorems.hex_bd.hex_69.Thm_Auto_aux_phiThree_factorA_deriv_zero_le
-- name    : Auto.aux_phiThree.factorA_deriv_zero_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:35.386841+00:00
-- url     : https://prove2.me/theorems/bd696361-8d9b-56ef-9d8d-9a706ec2c4d2
-- title:
--   aux phi Three: factor A deriv zero le
-- statement:
--   The aux phi Three construction uses the factor A deriv zero le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2351-L2367
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2351-L2367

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
open Auto.aux_phiThree

theorem Auto.aux_phiThree.factorA_deriv_zero_le (k : ℤ) (x : ℝ) (hx : |x| ≤ 1) :
    ‖iteratedDeriv 0 (factorA k) x‖ ≤ 4 := by sorry
