-- Prove2me | Theorems.hex_9a.hex_e4.Thm_Auto_aux_atomicOne_extendMiddle_prod
-- name    : Auto.aux_atomicOne_extendMiddle_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:46.17473+00:00
-- url     : https://prove2.me/theorems/9ae4061f-40ef-5d76-a801-f71b0713a762
-- title:
--   Auto: aux atomic One extend Middle prod
-- statement:
--   The Auto construction uses the aux atomic One extend Middle prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12154-L12169
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12154-L12169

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

theorem Auto.aux_atomicOne_extendMiddle_prod (x : Fin (OrderedFinpartition.atomic 1).length) :
    (∏ j, C_gaussianBumpDecay
      (((OrderedFinpartition.atomic 1).extendMiddle x).partSize j) 4) =
      C_gaussianBumpDecay 2 4 := by sorry
