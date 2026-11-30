-- Prove2me | Theorems.hex_8e.hex_f4.Thm_Auto_aux_exp_one_lt_three
-- name    : Auto.aux_exp_one_lt_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:26.074292+00:00
-- url     : https://prove2.me/theorems/8ef4f2f1-8c61-522b-8bcf-722fd581a16d
-- title:
--   Auto: aux exp one lt three
-- statement:
--   The Auto construction uses the aux exp one lt three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10879-L10882
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10879-L10882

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

theorem Auto.aux_exp_one_lt_three : Real.exp 1 < 3 := by sorry
