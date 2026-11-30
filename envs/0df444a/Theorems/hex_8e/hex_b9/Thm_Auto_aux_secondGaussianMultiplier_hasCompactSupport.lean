-- Prove2me | Theorems.hex_8e.hex_b9.Thm_Auto_aux_secondGaussianMultiplier_hasCompactSupport
-- name    : Auto.aux_secondGaussianMultiplier_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:22:57.860394+00:00
-- url     : https://prove2.me/theorems/8eb952ca-cee2-5743-9e9c-01ccf924bb69
-- title:
--   Auto: aux second Gaussian Multiplier has Compact Support
-- statement:
--   For `Auto.secondGaussianEstimate`, the multiplier has
--    compact support inherited from
--   the bump difference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13170-L13185
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13170-L13185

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

theorem Auto.aux_secondGaussianMultiplier_hasCompactSupport (phiHat : ℝ → ℂ) (mu lambda t nu : ℝ)
    (hlambda : lambda ≠ 0) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) :
    HasCompactSupport (secondGaussianMultiplier phiHat mu lambda t nu) := by sorry
