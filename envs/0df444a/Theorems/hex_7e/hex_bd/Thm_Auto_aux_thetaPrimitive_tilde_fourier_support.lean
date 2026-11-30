-- Prove2me | Theorems.hex_7e.hex_bd.Thm_Auto_aux_thetaPrimitive_tilde_fourier_support
-- name    : Auto.aux_thetaPrimitive_tilde_fourier_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:12:06.371238+00:00
-- url     : https://prove2.me/theorems/7ebdd927-a0a9-5428-b204-b21f82b3c852
-- title:
--   Auto: aux theta Primitive tilde fourier support
-- statement:
--   The Auto construction uses the aux theta Primitive tilde fourier support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4059-L4069
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4059-L4069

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

theorem Auto.aux_thetaPrimitive_tilde_fourier_support (b : windowBasedBumpFunctions) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) ⊆
      aux_frequencyAnnulus := by sorry
