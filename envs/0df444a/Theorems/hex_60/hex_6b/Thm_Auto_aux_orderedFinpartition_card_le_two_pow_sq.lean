-- Prove2me | Theorems.hex_60.hex_6b.Thm_Auto_aux_orderedFinpartition_card_le_two_pow_sq
-- name    : Auto.aux_orderedFinpartition_card_le_two_pow_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:41.382892+00:00
-- url     : https://prove2.me/theorems/606bf186-e4a1-4225-b0ef-5dfbdd6df244
-- title:
--   Auto: aux ordered Finpartition card le two pow sq
-- statement:
--   The Auto construction uses the aux ordered Finpartition card le two pow sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12006-L12009
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12006-L12009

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

theorem Auto.aux_orderedFinpartition_card_le_two_pow_sq (N : ℕ) :
    Fintype.card (OrderedFinpartition N) ≤ 2 ^ (N ^ 2) := by sorry
