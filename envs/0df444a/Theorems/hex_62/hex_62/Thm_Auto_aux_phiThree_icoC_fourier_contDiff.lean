-- Prove2me | Theorems.hex_62.hex_62.Thm_Auto_aux_phiThree_icoC_fourier_contDiff
-- name    : Auto.aux_phiThree.icoC_fourier_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:03:34.568332+00:00
-- url     : https://prove2.me/theorems/62620056-3097-5ec3-a78e-132ab83a5e80
-- title:
--   aux phi Three: ico C fourier cont Diff
-- statement:
--   The aux phi Three construction uses the ico C fourier cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2174-L2181
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2174-L2181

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
open Auto.aux_phiThree

theorem Auto.aux_phiThree.icoC_fourier_contDiff (q : ℕ) :
    ContDiff ℝ q (FourierTransform.fourier icoC) := by sorry
