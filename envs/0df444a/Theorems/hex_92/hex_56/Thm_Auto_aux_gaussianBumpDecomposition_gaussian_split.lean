-- Prove2me | Theorems.hex_92.hex_56.Thm_Auto_aux_gaussianBumpDecomposition_gaussian_split
-- name    : Auto.aux_gaussianBumpDecomposition_gaussian_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:43.238222+00:00
-- url     : https://prove2.me/theorems/925685b1-b494-470d-8560-462af3b1c704
-- title:
--   Auto: aux gaussian Bump Decomposition gaussian split
-- statement:
--   Auxiliary for gaussianBumpDecomposition: this factors a Gaussian at a larger scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14589-L14600
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14589-L14600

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

theorem Auto.aux_gaussianBumpDecomposition_gaussian_split {a b x : ℝ} (h : 0 ≤ b ^ 2 - a ^ 2) :
    Auto.gaussian (b * x) =
      Auto.gaussian (a * x) *
        Auto.gaussian (Real.sqrt (b ^ 2 - a ^ 2) * x) := by sorry
