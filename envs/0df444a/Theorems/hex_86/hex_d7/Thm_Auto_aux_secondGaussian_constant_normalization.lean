-- Prove2me | Theorems.hex_86.hex_d7.Thm_Auto_aux_secondGaussian_constant_normalization
-- name    : Auto.aux_secondGaussian_constant_normalization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:51:03.740259+00:00
-- url     : https://prove2.me/theorems/86d74dd8-78e1-5c0d-9ee9-b50416eb0401
-- title:
--   Auto: aux second Gaussian constant normalization
-- statement:
--   For `Auto.secondGaussianEstimate`, this rewrites the
--    unnormalized tail estimate in
--   the exact Fourier-normalized constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13525-L13587
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13525-L13587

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

theorem Auto.aux_secondGaussian_constant_normalization (N : ℕ) (c : ℝ) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      (8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) =
      c * C_secondGaussianEstimate N := by sorry
