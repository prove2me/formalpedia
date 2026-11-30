-- Prove2me | Theorems.hex_db.hex_00.Thm_Auto_aux_N3_11_middle_prod_bound
-- name    : Auto.aux_N3_11_middle_prod_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:27.842131+00:00
-- url     : https://prove2.me/theorems/db002f8d-6421-4e86-84f9-95ad055a5bd8
-- title:
--   Auto: aux N3 11 middle prod bound
-- statement:
--   The Auto construction uses the aux N3 11 middle prod bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12448-L12473
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12448-L12473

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

theorem Auto.aux_N3_11_middle_prod_bound
    (x : Fin ((OrderedFinpartition.atomic 1).extendLeft).length) :
    (∏ j, C_gaussianBumpDecay
      (((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x).partSize j) 5) ≤
      328320 * 25920 := by sorry
