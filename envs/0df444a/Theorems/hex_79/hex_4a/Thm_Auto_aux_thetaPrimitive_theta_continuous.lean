-- Prove2me | Theorems.hex_79.hex_4a.Thm_Auto_aux_thetaPrimitive_theta_continuous
-- name    : Auto.aux_thetaPrimitive_theta_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:50.325212+00:00
-- url     : https://prove2.me/theorems/794adb8f-978c-4bad-89fd-7541ef7e0df2
-- title:
--   Auto: aux theta Primitive theta continuous
-- statement:
--   The Auto construction uses the aux theta Primitive theta continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3880-L3884
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3880-L3884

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

theorem Auto.aux_thetaPrimitive_theta_continuous (b : windowBasedBumpFunctions) :
    Continuous (windowBasedBumpFunctions.theta b) := by sorry
