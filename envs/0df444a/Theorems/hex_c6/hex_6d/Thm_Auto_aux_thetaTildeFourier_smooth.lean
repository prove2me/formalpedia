-- Prove2me | Theorems.hex_c6.hex_6d.Thm_Auto_aux_thetaTildeFourier_smooth
-- name    : Auto.aux_thetaTildeFourier_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:33.174076+00:00
-- url     : https://prove2.me/theorems/c66dfe1e-b3ec-50d6-8689-1ef78d87a27c
-- title:
--   Auto: aux theta Tilde Fourier smooth
-- statement:
--   The Auto construction uses the aux theta Tilde Fourier smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4860-L4872
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4860-L4872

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

theorem Auto.aux_thetaTildeFourier_smooth (b : windowBasedBumpFunctions) :
    ContDiff ℝ 3 (aux_thetaTildeFourier b) := by sorry
