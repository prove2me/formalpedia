-- Prove2me | Theorems.hex_52.hex_e4.Thm_Auto_aux_C_secondGaussianEstimate_three_eq
-- name    : Auto.aux_C_secondGaussianEstimate_three_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:56.902987+00:00
-- url     : https://prove2.me/theorems/52e4ffa9-a4a4-4a39-af4a-bc0460f18ab2
-- title:
--   Auto: aux C second Gaussian Estimate three eq
-- statement:
--   The Auto construction uses the aux C second Gaussian Estimate three eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13782-L13788
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13782-L13788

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

theorem Auto.aux_C_secondGaussianEstimate_three_eq : C_secondGaussianEstimate 3 =
    8 * ((((2 * Real.pi)⁻¹) ^ 3 * C_gaussianBumpEstimate 0 * C_faaDiBruno 3) +
      (3 * ((2 * Real.pi)⁻¹) ^ 2 * C_gaussianBumpEstimate 1 * C_faaDiBruno 2) +
      (3 * (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 2 * C_faaDiBruno 1) +
      (C_gaussianBumpEstimate 3 * C_faaDiBruno 0)) := by sorry
