-- Prove2me | Theorems.hex_94.hex_20.Thm_Auto_aux_phiThree_factorA_scale_two
-- name    : Auto.aux_phiThree.factorA_scale_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:09.504502+00:00
-- url     : https://prove2.me/theorems/94204100-cf94-5939-ae69-2841e88a0cb3
-- title:
--   aux phi Three: factor A scale two
-- statement:
--   The aux phi Three construction uses the factor A scale two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2261-L2265
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2261-L2265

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

theorem Auto.aux_phiThree.factorA_scale_two (k : ℤ) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (2 : ℕ) = (2 : ℝ) ^ (-k) := by sorry
