-- Prove2me | Theorems.hex_d9.hex_47.Thm_Auto_aux_faaDiBruno_partSize_sum
-- name    : Auto.aux_faaDiBruno_partSize_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:12.322476+00:00
-- url     : https://prove2.me/theorems/d947acd7-895e-4980-88d3-2be4475e9f96
-- title:
--   Auto: aux faa Di Bruno part Size sum
-- statement:
--   The Auto construction uses the aux faa Di Bruno part Size sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11560-L11562
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11560-L11562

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

theorem Auto.aux_faaDiBruno_partSize_sum {N : ℕ} (c : OrderedFinpartition N) :
    ∑ j, c.partSize j = N := by sorry
