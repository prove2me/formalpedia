-- Prove2me | Theorems.hex_58.hex_63.Thm_Auto_aux_gaussianBumpDecomposition_oneSubGaussian_pos
-- name    : Auto.aux_gaussianBumpDecomposition_oneSubGaussian_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:06.147948+00:00
-- url     : https://prove2.me/theorems/586300e7-634b-48ea-8188-076ffb8b053c
-- title:
--   Auto: aux gaussian Bump Decomposition one Sub Gaussian pos
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the complementary Gaussian factor is positive
--   away from zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14312-L14318
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14312-L14318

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

theorem Auto.aux_gaussianBumpDecomposition_oneSubGaussian_pos {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    0 < 1 - Auto.gaussian (t * x) := by sorry
