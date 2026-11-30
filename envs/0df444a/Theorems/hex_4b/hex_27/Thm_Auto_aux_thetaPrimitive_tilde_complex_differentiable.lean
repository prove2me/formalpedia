-- Prove2me | Theorems.hex_4b.hex_27.Thm_Auto_aux_thetaPrimitive_tilde_complex_differentiable
-- name    : Auto.aux_thetaPrimitive_tilde_complex_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:24.693098+00:00
-- url     : https://prove2.me/theorems/4b2715ca-7b92-5038-8562-0583728f4512
-- title:
--   Auto: aux theta Primitive tilde complex differentiable
-- statement:
--   The Auto construction uses the aux theta Primitive tilde complex differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3958-L3962
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3958-L3962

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

theorem Auto.aux_thetaPrimitive_tilde_complex_differentiable
    (b : windowBasedBumpFunctions) :
    Differentiable ℝ (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) := by sorry
