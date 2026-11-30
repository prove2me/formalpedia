-- Prove2me | Theorems.hex_80.hex_ef.Thm_Auto_aux_TphiThree_G_continuous
-- name    : Auto.aux_TphiThree_G_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:01:44.644305+00:00
-- url     : https://prove2.me/theorems/80efe95f-5950-507f-bd08-c9f78d80158f
-- title:
--   Auto: aux Tphi Three G continuous
-- statement:
--   The Auto construction uses the aux Tphi Three G continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3336-L3347
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3336-L3347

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

theorem Auto.aux_TphiThree_G_continuous (b : windowBasedBumpFunctions) :
    Continuous (aux_TphiThree_G b) := by sorry
