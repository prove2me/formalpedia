-- Prove2me | Theorems.hex_95.hex_43.Thm_Auto_aux_C_gaussianBumpEstimate_one_eq
-- name    : Auto.aux_C_gaussianBumpEstimate_one_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:33.942851+00:00
-- url     : https://prove2.me/theorems/95434dfc-09e3-4e6b-866f-97bab2774eb3
-- title:
--   Auto: aux C gaussian Bump Estimate one eq
-- statement:
--   The Auto construction uses the aux C gaussian Bump Estimate one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11105-L11111
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11105-L11111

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

theorem Auto.aux_C_gaussianBumpEstimate_one_eq :
    C_gaussianBumpEstimate 1 = Real.exp Real.pi * (1 + (2 * Real.pi)⁻¹) := by sorry
