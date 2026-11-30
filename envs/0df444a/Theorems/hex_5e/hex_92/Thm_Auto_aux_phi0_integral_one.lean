-- Prove2me | Theorems.hex_5e.hex_92.Thm_Auto_aux_phi0_integral_one
-- name    : Auto.aux_phi0_integral_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:13.565106+00:00
-- url     : https://prove2.me/theorems/5e920af7-6d1f-4dfc-a543-c5b000c61edf
-- title:
--   Auto: aux phi0 integral one
-- statement:
--   The Auto construction uses the aux phi0 integral one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L974-L981
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L974-L981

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

theorem Auto.aux_phi0_integral_one (b : windowBasedBumpFunctions) :
    ∫ x : ℝ, b.phi0 x = 1 := by sorry
