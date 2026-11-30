-- Prove2me | Theorems.hex_79.hex_65.Thm_Auto_aux_diagonalSquareRoot_sqrtGaussianKernel_real
-- name    : Auto.aux_diagonalSquareRoot_sqrtGaussianKernel_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:59.065398+00:00
-- url     : https://prove2.me/theorems/7965890d-be44-4b4e-9012-fa873d728f5e
-- title:
--   Auto: aux diagonal Square Root sqrt Gaussian Kernel real
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this identifies the real square-root-Gaussian kernel with its complex
--   inverse Fourier transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7905-L7914
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7905-L7914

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

theorem Auto.aux_diagonalSquareRoot_sqrtGaussianKernel_real (x : ℝ) :
    aux_sqrtGaussianKernel x = (aux_sqrtGaussianDecayKernel x : ℂ) := by sorry
