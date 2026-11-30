-- Prove2me | Theorems.hex_6b.hex_a6.Thm_Auto_aux_diagonalSquareRoot_rhoScale_hasDerivAt
-- name    : Auto.aux_diagonalSquareRoot_rhoScale_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:31.118294+00:00
-- url     : https://prove2.me/theorems/6ba609c0-e254-4149-935e-cb6e533a4902
-- title:
--   Auto: aux diagonal Square Root rho Scale has Deriv At
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this applies the chain rule to the scaled
--   square-root Gaussian kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9232-L9241
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9232-L9241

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

theorem Auto.aux_diagonalSquareRoot_rhoScale_hasDerivAt (r x : ℝ) (_hr : 0 < r) :
    HasDerivAt (aux_diagonalSquareRoot_rhoScale r)
      (r⁻¹ * deriv aux_sqrtGaussianDecayKernel (r⁻¹ * x) * r⁻¹) x := by sorry
