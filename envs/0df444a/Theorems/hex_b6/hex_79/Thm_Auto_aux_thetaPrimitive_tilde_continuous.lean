-- Prove2me | Theorems.hex_b6.hex_79.Thm_Auto_aux_thetaPrimitive_tilde_continuous
-- name    : Auto.aux_thetaPrimitive_tilde_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:18.540128+00:00
-- url     : https://prove2.me/theorems/b679d452-420e-54a1-b3b9-3f535cfe82e9
-- title:
--   Auto: aux theta Primitive tilde continuous
-- statement:
--   The Auto construction uses the aux theta Primitive tilde continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3824-L3833
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3824-L3833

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

theorem Auto.aux_thetaPrimitive_tilde_continuous (b : windowBasedBumpFunctions) :
    Continuous (windowBasedBumpFunctions.thetaTilde b) := by sorry
