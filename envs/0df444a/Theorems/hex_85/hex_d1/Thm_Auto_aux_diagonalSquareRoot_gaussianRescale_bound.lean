-- Prove2me | Theorems.hex_85.hex_d1.Thm_Auto_aux_diagonalSquareRoot_gaussianRescale_bound
-- name    : Auto.aux_diagonalSquareRoot_gaussianRescale_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:34.359804+00:00
-- url     : https://prove2.me/theorems/85d18d3a-0a41-5f9a-9bb5-785be55af6ef
-- title:
--   Auto: aux diagonal Square Root gaussian Rescale bound
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this is Gaussian bump decay after positive rescaling.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8272-L8286
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8272-L8286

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

theorem Auto.aux_diagonalSquareRoot_gaussianRescale_bound (s x : ℝ) (hs : 0 < s) (N : ℕ) :
    |gaussianRescale s x| ≤ C_gaussianBumpDecay 0 N * scaledBracketBump N s x := by sorry
