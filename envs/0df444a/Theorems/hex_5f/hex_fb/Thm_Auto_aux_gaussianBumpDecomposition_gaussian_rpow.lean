-- Prove2me | Theorems.hex_5f.hex_fb.Thm_Auto_aux_gaussianBumpDecomposition_gaussian_rpow
-- name    : Auto.aux_gaussianBumpDecomposition_gaussian_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:22.611516+00:00
-- url     : https://prove2.me/theorems/5ffb956c-0f90-5f2e-847c-867274f30b3f
-- title:
--   Auto: aux gaussian Bump Decomposition gaussian rpow
-- statement:
--   Auxiliary for gaussianBumpDecomposition: a real Gaussian power rescales its argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14579-L14586
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14579-L14586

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

theorem Auto.aux_gaussianBumpDecomposition_gaussian_rpow (a s x : ℝ) (hs : 0 ≤ s) :
    Auto.gaussian (a * x) ^ s = Auto.gaussian (a * Real.sqrt s * x) := by sorry
