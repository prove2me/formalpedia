-- Prove2me | Theorems.hex_d0.hex_2e.Thm_Auto_aux_C_secondGaussianEstimate_bound
-- name    : Auto.aux_C_secondGaussianEstimate_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:10:22.850486+00:00
-- url     : https://prove2.me/theorems/d02e9bf0-5d71-565a-b701-33cbb83b2ea7
-- title:
--   Auto: aux C second Gaussian Estimate bound
-- statement:
--   The general explicit bound for the second-Gaussian constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13791-L13896
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13791-L13896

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

theorem Auto.aux_C_secondGaussianEstimate_bound (N : ℕ) :
    C_secondGaussianEstimate N ≤ (2 : ℝ) ^ (20 * (N + 1) ^ 3) := by sorry
