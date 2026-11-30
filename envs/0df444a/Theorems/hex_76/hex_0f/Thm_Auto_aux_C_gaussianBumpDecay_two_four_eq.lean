-- Prove2me | Theorems.hex_76.hex_0f.Thm_Auto_aux_C_gaussianBumpDecay_two_four_eq
-- name    : Auto.aux_C_gaussianBumpDecay_two_four_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:03:12.062967+00:00
-- url     : https://prove2.me/theorems/760f84f7-5481-50fc-b76e-1f7f8ebf5b82
-- title:
--   Auto: aux C gaussian Bump Decay two four eq
-- statement:
--   The Auto construction uses the aux C gaussian Bump Decay two four eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12185-L12190
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12185-L12190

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

theorem Auto.aux_C_gaussianBumpDecay_two_four_eq :
    C_gaussianBumpDecay 2 4 = 45600 := by sorry
