-- Prove2me | Theorems.hex_6b.hex_35.Thm_Auto_aux_faaAtomicOne_sum_branches
-- name    : Auto.aux_faaAtomicOne_sum_branches
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:32.081279+00:00
-- url     : https://prove2.me/theorems/6b359278-ee61-49ca-b36c-1f28dd08a66c
-- title:
--   Auto: aux faa Atomic One sum branches
-- statement:
--   The Auto construction uses the aux faa Atomic One sum branches property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12530-L12553
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12530-L12553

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

theorem Auto.aux_faaAtomicOne_sum_branches (F : OrderedFinpartition 3 → ℝ) :
    (∑ x : Fin (OrderedFinpartition.atomic 1).length,
      (F ((OrderedFinpartition.atomic 1).extendMiddle x).extendLeft +
        ∑ x_1 : Fin ((OrderedFinpartition.atomic 1).extendMiddle x).length,
          F (((OrderedFinpartition.atomic 1).extendMiddle x).extendMiddle x_1))) =
      F (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendLeft) +
        F (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
          aux_faaAtomicOneMiddleIndex) := by sorry
