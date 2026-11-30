-- Prove2me | Theorems.hex_ab.hex_3d.Thm_Auto_aux_C_secondGaussianEstimate_one_lt
-- name    : Auto.aux_C_secondGaussianEstimate_one_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:08.380853+00:00
-- url     : https://prove2.me/theorems/ab3dcdee-9300-4293-aca4-a37c32f8c66e
-- title:
--   Auto: aux C second Gaussian Estimate one lt
-- statement:
--   The Auto construction uses the aux C second Gaussian Estimate one lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13915-L13944
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13915-L13944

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

theorem Auto.aux_C_secondGaussianEstimate_one_lt :
    C_secondGaussianEstimate 1 < (2 : ℝ) ^ 22 := by sorry
