-- Prove2me | Theorems.hex_4c.hex_59.Thm_Auto_aux_C_gaussianBumpEstimate_bound
-- name    : Auto.aux_C_gaussianBumpEstimate_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:18.164117+00:00
-- url     : https://prove2.me/theorems/4c59063a-fdc0-5d3d-9ffe-b8cb04888bcc
-- title:
--   Auto: aux C gaussian Bump Estimate bound
-- statement:
--   The Auto construction uses the aux C gaussian Bump Estimate bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11038-L11099
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11038-L11099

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

theorem Auto.aux_C_gaussianBumpEstimate_bound (N : ℕ) :
    C_gaussianBumpEstimate N ≤ (2 : ℝ) ^ (8 * (N + 1) ^ 2) := by sorry
