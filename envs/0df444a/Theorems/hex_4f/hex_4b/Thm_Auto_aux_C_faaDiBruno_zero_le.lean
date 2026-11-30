-- Prove2me | Theorems.hex_4f.hex_4b.Thm_Auto_aux_C_faaDiBruno_zero_le
-- name    : Auto.aux_C_faaDiBruno_zero_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:04:09.994949+00:00
-- url     : https://prove2.me/theorems/4f4b21c9-f52f-5d14-8184-fccfefbf233c
-- title:
--   Auto: aux C faa Di Bruno zero le
-- statement:
--   The Auto construction uses the aux C faa Di Bruno zero le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12062-L12071
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12062-L12071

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

theorem Auto.aux_C_faaDiBruno_zero_le : C_faaDiBruno 0 ≤ 72 := by sorry
