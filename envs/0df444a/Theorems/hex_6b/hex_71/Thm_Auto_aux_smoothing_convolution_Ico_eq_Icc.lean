-- Prove2me | Theorems.hex_6b.hex_71.Thm_Auto_aux_smoothing_convolution_Ico_eq_Icc
-- name    : Auto.aux_smoothing_convolution_Ico_eq_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:19.232556+00:00
-- url     : https://prove2.me/theorems/6b71cbc5-4a78-4de5-bb3b-4624cf4b93ab
-- title:
--   Auto: aux smoothing convolution Ico eq Icc
-- statement:
--   The Auto construction uses the aux smoothing convolution Ico eq Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1126-L1133
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1126-L1133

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

theorem Auto.aux_smoothing_convolution_Ico_eq_Icc (g : ℝ → ℝ) :
    aux_realConvolution (aux_indicator (Set.Ico (0 : ℝ) 1)) g =
      aux_realConvolution (aux_indicator (Set.Icc (0 : ℝ) 1)) g := by sorry
