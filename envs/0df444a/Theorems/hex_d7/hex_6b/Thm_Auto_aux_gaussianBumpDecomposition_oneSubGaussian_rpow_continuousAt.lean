-- Prove2me | Theorems.hex_d7.hex_6b.Thm_Auto_aux_gaussianBumpDecomposition_oneSubGaussian_rpow_continuousAt
-- name    : Auto.aux_gaussianBumpDecomposition_oneSubGaussian_rpow_continuousAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:12.565487+00:00
-- url     : https://prove2.me/theorems/d76b9300-eef1-4294-bfd0-bbfb2767a83d
-- title:
--   Auto: aux gaussian Bump Decomposition one Sub Gaussian rpow continuous At
-- statement:
--   Auxiliary for gaussianBumpDecomposition: continuity of the remainder real power away
--   from zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14342-L14350
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14342-L14350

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

theorem Auto.aux_gaussianBumpDecomposition_oneSubGaussian_rpow_continuousAt {t nu x : ℝ}
    (ht : 0 < t) (hx : x ≠ 0) :
    ContinuousAt (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu) x := by sorry
