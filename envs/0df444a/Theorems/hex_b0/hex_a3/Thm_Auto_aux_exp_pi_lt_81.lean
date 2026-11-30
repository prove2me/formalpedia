-- Prove2me | Theorems.hex_b0.hex_a3.Thm_Auto_aux_exp_pi_lt_81
-- name    : Auto.aux_exp_pi_lt_81
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:15:58.921614+00:00
-- url     : https://prove2.me/theorems/b0a3fb34-4544-5f3e-b259-2c2587f4319a
-- title:
--   Auto: aux exp pi lt 81
-- statement:
--   The Auto construction uses the aux exp pi lt 81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10895-L10904
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10895-L10904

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

theorem Auto.aux_exp_pi_lt_81 : Real.exp Real.pi < 81 := by sorry
