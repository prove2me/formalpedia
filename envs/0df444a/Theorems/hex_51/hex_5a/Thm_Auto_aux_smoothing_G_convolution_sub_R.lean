-- Prove2me | Theorems.hex_51.hex_5a.Thm_Auto_aux_smoothing_G_convolution_sub_R
-- name    : Auto.aux_smoothing_G_convolution_sub_R
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:49.597578+00:00
-- url     : https://prove2.me/theorems/515abee2-f1de-51f2-b1b0-e419bd44b10c
-- title:
--   Auto: aux smoothing G convolution sub R
-- statement:
--   The Auto construction uses the aux smoothing G convolution sub R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1422-L1437
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1422-L1437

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

theorem Auto.aux_smoothing_G_convolution_sub_R
    (b : windowBasedBumpFunctions) (k l : ℤ) :
    aux_realConvolution (aux_smoothing_G b)
      (fun x ↦ aux_smoothing_R b k x - aux_smoothing_R b l x) =
      fun x ↦ aux_realConvolution (aux_smoothing_G b) (aux_smoothing_R b k) x -
        aux_realConvolution (aux_smoothing_G b) (aux_smoothing_R b l) x := by sorry
