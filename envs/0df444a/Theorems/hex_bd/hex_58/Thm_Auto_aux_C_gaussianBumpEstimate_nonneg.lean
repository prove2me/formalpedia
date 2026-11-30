-- Prove2me | Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
-- name    : Auto.aux_C_gaussianBumpEstimate_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:28:59.121795+00:00
-- url     : https://prove2.me/theorems/bd585ff8-094e-5e30-aca2-dee435fb3b39
-- title:
--   Auto: aux C gaussian Bump Estimate nonneg
-- statement:
--   For `Auto.gaussianBumpEstimate`, the explicit Gaussian-bump
--    constant is
--   nonnegative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10592-L10609
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10592-L10609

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

theorem Auto.aux_C_gaussianBumpEstimate_nonneg (N : ℕ) :
    0 ≤ C_gaussianBumpEstimate N := by sorry
