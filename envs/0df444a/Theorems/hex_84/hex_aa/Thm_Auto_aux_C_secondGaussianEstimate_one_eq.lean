-- Prove2me | Theorems.hex_84.hex_aa.Thm_Auto_aux_C_secondGaussianEstimate_one_eq
-- name    : Auto.aux_C_secondGaussianEstimate_one_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:10:10.085387+00:00
-- url     : https://prove2.me/theorems/84aac037-a0c1-5cde-aaf7-dd2a0a7df9be
-- title:
--   Auto: aux C second Gaussian Estimate one eq
-- statement:
--   The Auto construction uses the aux C second Gaussian Estimate one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13769-L13773
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13769-L13773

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

theorem Auto.aux_C_secondGaussianEstimate_one_eq : C_secondGaussianEstimate 1 =
    8 * (((2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 0 * C_faaDiBruno 1) +
      (C_gaussianBumpEstimate 1 * C_faaDiBruno 0)) := by sorry
