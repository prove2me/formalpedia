-- Prove2me | Theorems.hex_5a.hex_29.Thm_Auto_aux_C_derivativeEstimateForG_three_le_fourHundredEightySix
-- name    : Auto.aux_C_derivativeEstimateForG_three_le_fourHundredEightySix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:42.098033+00:00
-- url     : https://prove2.me/theorems/5a290199-091c-476f-a9a4-23df4e9e5345
-- title:
--   Auto: aux C derivative Estimate For G three le four Hundred Eighty Six
-- statement:
--   The Auto construction uses the aux C derivative Estimate For G three le four Hundred Eighty Six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12613-L12618
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12613-L12618

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_C_derivativeEstimateForG_three_le_fourHundredEightySix :
    C_derivativeEstimateForG 3 ≤ 486 := by sorry
