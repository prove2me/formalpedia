-- Prove2me | Theorems.hex_9d.hex_41.Thm_Auto_aux_gaussianBumpDecomposition_gaussianDifference_rpow_continuousAt
-- name    : Auto.aux_gaussianBumpDecomposition_gaussianDifference_rpow_continuousAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:10:39.217148+00:00
-- url     : https://prove2.me/theorems/9d41a0e4-2d6d-5466-b2a8-5f2eefec4d2a
-- title:
--   Auto: aux gaussian Bump Decomposition gaussian Difference rpow continuous At
-- statement:
--   Auxiliary for gaussianBumpDecomposition: continuity of the Gaussian-difference real
--   power away from zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14324-L14336
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14324-L14336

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

theorem Auto.aux_gaussianBumpDecomposition_gaussianDifference_rpow_continuousAt {a b nu x : ℝ}
    (ha : 0 < a) (hab : 2 * a ≤ b) (hx : x ≠ 0) :
    ContinuousAt (fun y : ℝ =>
      ((Auto.gaussian (a * y) - Auto.gaussian (b * y)) ^ nu : ℝ)) x := by sorry
