-- Prove2me | Theorems.hex_6b.hex_23.Thm_Auto_aux_C_faaDiBruno_two_sum_bound
-- name    : Auto.aux_C_faaDiBruno_two_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:17.295457+00:00
-- url     : https://prove2.me/theorems/6b23117d-16d8-4374-b313-b3c9c4682745
-- title:
--   Auto: aux C faa Di Bruno two sum bound
-- statement:
--   The Auto construction uses the aux C faa Di Bruno two sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12301-L12333
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12301-L12333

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

theorem Auto.aux_C_faaDiBruno_two_sum_bound :
    ∑ c : OrderedFinpartition 2,
      C_derivativeEstimateForG c.length *
        (∏ j, C_gaussianBumpDecay (c.partSize j) 4) ≤
      54 * 3600 * 3600 + 9 * 45600 := by sorry
