-- Prove2me | Theorems.hex_90.hex_a3.Thm_Auto_aux_diagonalSquareRoot_inverseRho_scaled
-- name    : Auto.aux_diagonalSquareRoot_inverseRho_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:50:20.892322+00:00
-- url     : https://prove2.me/theorems/90a3d82b-a9a8-5691-a9a9-e3aa2f4ba4a0
-- title:
--   Auto: aux diagonal Square Root inverse Rho scaled
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this evaluates the inverse transform of the scaled square-root
--   Gaussian profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8003-L8008
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8003-L8008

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

theorem Auto.aux_diagonalSquareRoot_inverseRho_scaled (r x : ℝ) (hr : 0 < r) :
    FourierTransformInv.fourierInv
        (fun ξ : ℝ => aux_sqrtGaussianFrequencyProfile (r * ξ)) x =
      (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * x) := by sorry
