-- Prove2me | Theorems.hex_91.hex_e3.Thm_Auto_aux_N3_middle_left_prod
-- name    : Auto.aux_N3_middle_left_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:36.348686+00:00
-- url     : https://prove2.me/theorems/91e3d11a-4803-48f5-b462-19ea83178d18
-- title:
--   Auto: aux N3 middle left prod
-- statement:
--   The Auto construction uses the aux N3 middle left prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12475-L12485
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12475-L12485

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

theorem Auto.aux_N3_middle_left_prod :
    (∏ j, C_gaussianBumpDecay
      (((OrderedFinpartition.atomic 1).extendMiddle
        aux_faaAtomicOneIndex).extendLeft.partSize j) 5) =
      C_gaussianBumpDecay 2 5 * C_gaussianBumpDecay 1 5 := by sorry
