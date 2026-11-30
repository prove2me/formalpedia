-- Prove2me | Theorems.hex_b1.hex_4a.Thm_Auto_aux_C_faaDiBruno_three_sum_bound
-- name    : Auto.aux_C_faaDiBruno_three_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:06.805562+00:00
-- url     : https://prove2.me/theorems/b14a4e79-ad14-4955-95b5-eb7db6460e6c
-- title:
--   Auto: aux C faa Di Bruno three sum bound
-- statement:
--   The Auto construction uses the aux C faa Di Bruno three sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12739-L12768
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12739-L12768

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

theorem Auto.aux_C_faaDiBruno_three_sum_bound :
    (∑ c : OrderedFinpartition 3,
      C_derivativeEstimateForG c.length *
        (∏ j, C_gaussianBumpDecay (c.partSize j) 5)) ≤
      8464708402398720 := by sorry
