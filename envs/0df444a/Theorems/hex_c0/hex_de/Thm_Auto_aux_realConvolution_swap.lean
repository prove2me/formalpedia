-- Prove2me | Theorems.hex_c0.hex_de.Thm_Auto_aux_realConvolution_swap
-- name    : Auto.aux_realConvolution_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:16:05.320187+00:00
-- url     : https://prove2.me/theorems/c0de1fbd-28b8-4648-b783-1f355e17a1e0
-- title:
--   Auto: aux real Convolution swap
-- statement:
--   The Auto construction uses the aux real Convolution swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L688-L698
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L688-L698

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

theorem Auto.aux_realConvolution_swap (f g : ℝ → ℝ) (x : ℝ) :
    aux_realConvolution f g x = ∫ p : ℝ, f (x - p) * g p := by sorry
