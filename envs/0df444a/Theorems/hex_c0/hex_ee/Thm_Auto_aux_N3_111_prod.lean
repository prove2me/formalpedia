-- Prove2me | Theorems.hex_c0.hex_ee.Thm_Auto_aux_N3_111_prod
-- name    : Auto.aux_N3_111_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:10.1262+00:00
-- url     : https://prove2.me/theorems/c0eef514-6a7b-55dc-8ab9-3932202d606d
-- title:
--   Auto: aux N3 111 prod
-- statement:
--   The Auto construction uses the aux N3 111 prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12439-L12446
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12439-L12446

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

theorem Auto.aux_N3_111_prod :
    (∏ j, C_gaussianBumpDecay
      ((OrderedFinpartition.atomic 1).extendLeft.extendLeft.partSize j) 5) =
      C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 1 5 := by sorry
