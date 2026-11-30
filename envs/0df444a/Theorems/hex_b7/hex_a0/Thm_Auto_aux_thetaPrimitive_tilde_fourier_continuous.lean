-- Prove2me | Theorems.hex_b7.hex_a0.Thm_Auto_aux_thetaPrimitive_tilde_fourier_continuous
-- name    : Auto.aux_thetaPrimitive_tilde_fourier_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:05:09.032766+00:00
-- url     : https://prove2.me/theorems/b7a0fb09-d8e1-45ee-a9d8-56011cd010ce
-- title:
--   Auto: aux theta Primitive tilde fourier continuous
-- statement:
--   The Auto construction uses the aux theta Primitive tilde fourier continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3984-L3998
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3984-L3998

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

theorem Auto.aux_thetaPrimitive_tilde_fourier_continuous (b : windowBasedBumpFunctions) :
    Continuous (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) := by sorry
