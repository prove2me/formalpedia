-- Prove2me | Theorems.hex_54.hex_67.Thm_Auto_aux_C_faaDiBruno_one_eq
-- name    : Auto.aux_C_faaDiBruno_one_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:43.391387+00:00
-- url     : https://prove2.me/theorems/5467d089-1819-51b7-9fb6-e711dc85b2b1
-- title:
--   Auto: aux C faa Di Bruno one eq
-- statement:
--   The Auto construction uses the aux C faa Di Bruno one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12118-L12124
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12118-L12124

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

theorem Auto.aux_C_faaDiBruno_one_eq :
    C_faaDiBruno 1 = 4 * C_derivativeEstimateForG 1 * C_gaussianBumpDecay 1 3 := by sorry
