-- Prove2me | Theorems.hex_a2.hex_a6.Thm_Auto_aux_phiThreeBC_B_contDiff
-- name    : Auto.aux_phiThreeBC.B_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:37.271638+00:00
-- url     : https://prove2.me/theorems/a2a673e3-149b-54a5-abf0-e926a25574ae
-- title:
--   aux phi Three BC: B cont Diff
-- statement:
--   The aux phi Three BC construction uses the B cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2416-L2418
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2416-L2418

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
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeBC.B_contDiff (b : windowBasedBumpFunctions) (k : ℤ) :
    ContDiff ℝ 3 (B b k) := by sorry
