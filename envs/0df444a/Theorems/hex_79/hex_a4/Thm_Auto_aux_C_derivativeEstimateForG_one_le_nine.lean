-- Prove2me | Theorems.hex_79.hex_a4.Thm_Auto_aux_C_derivativeEstimateForG_one_le_nine
-- name    : Auto.aux_C_derivativeEstimateForG_one_le_nine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:03:28.64911+00:00
-- url     : https://prove2.me/theorems/79a4c7e9-ddd4-503a-8718-74d9895cd9a7
-- title:
--   Auto: aux C derivative Estimate For G one le nine
-- statement:
--   The Auto construction uses the aux C derivative Estimate For G one le nine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12599-L12604
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12599-L12604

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

theorem Auto.aux_C_derivativeEstimateForG_one_le_nine :
    C_derivativeEstimateForG 1 ≤ 9 := by sorry
