-- Prove2me | Theorems.hex_d1.hex_8a.Thm_Auto_aux_third_rpow_neg_eq_three_pow
-- name    : Auto.aux_third_rpow_neg_eq_three_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:02:45.246136+00:00
-- url     : https://prove2.me/theorems/d18a2576-ce85-5fed-84b7-974cb37c38e1
-- title:
--   Auto: aux third rpow neg eq three pow
-- statement:
--   The Auto construction uses the aux third rpow neg eq three pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11852-L11856
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11852-L11856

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

theorem Auto.aux_third_rpow_neg_eq_three_pow (q : ℕ) :
    Real.rpow (1 / 3 : ℝ) (-((q + 1 : ℕ) : ℝ)) = (3 : ℝ) ^ (q + 1) := by sorry
