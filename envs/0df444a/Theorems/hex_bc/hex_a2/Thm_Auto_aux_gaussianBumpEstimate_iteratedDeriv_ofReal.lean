-- Prove2me | Theorems.hex_bc.hex_a2.Thm_Auto_aux_gaussianBumpEstimate_iteratedDeriv_ofReal
-- name    : Auto.aux_gaussianBumpEstimate_iteratedDeriv_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:27:17.464052+00:00
-- url     : https://prove2.me/theorems/bca28d6e-c81e-427d-8956-6a5eea511ce8
-- title:
--   Auto: aux gaussian Bump Estimate iterated Deriv of Real
-- statement:
--   For `Auto.gaussianBumpEstimate`, iterated derivatives
--    commute with coercion from
--   real-valued functions to complex-valued functions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10620-L10639
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10620-L10639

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

theorem Auto.aux_gaussianBumpEstimate_iteratedDeriv_ofReal (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (n + 1) f) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => (f y : ℂ)) x =
      ((iteratedDeriv n f x : ℝ) : ℂ) := by sorry
