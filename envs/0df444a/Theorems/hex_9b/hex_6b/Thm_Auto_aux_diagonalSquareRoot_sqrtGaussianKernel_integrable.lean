-- Prove2me | Theorems.hex_9b.hex_6b.Thm_Auto_aux_diagonalSquareRoot_sqrtGaussianKernel_integrable
-- name    : Auto.aux_diagonalSquareRoot_sqrtGaussianKernel_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:52.489316+00:00
-- url     : https://prove2.me/theorems/9b6b0228-f84e-4d00-aede-b22533d285f8
-- title:
--   Auto: aux diagonal Square Root sqrt Gaussian Kernel integrable
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this supplies the integrability needed for Fourier convolution of the
--   square-root-Gaussian kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7921-L7931
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7921-L7931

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

theorem Auto.aux_diagonalSquareRoot_sqrtGaussianKernel_integrable :
    Integrable aux_sqrtGaussianKernel := by sorry
