-- Prove2me | Theorems.hex_84.hex_bb.Thm_Auto_aux_phiThree_factorA_scale_one
-- name    : Auto.aux_phiThree.factorA_scale_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:38.761837+00:00
-- url     : https://prove2.me/theorems/84bbeb0d-15f8-4409-aa66-1ac82691a2db
-- title:
--   aux phi Three: factor A scale one
-- statement:
--   The aux phi Three construction uses the factor A scale one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2256-L2259
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2256-L2259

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

theorem Auto.aux_phiThree.factorA_scale_one (k : ℤ) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (1 : ℕ) = 1 := by sorry
