-- Prove2me | Theorems.hex_6c.hex_7c.Thm_Auto_aux_derivativeDiagonalSquareRoot_hasDerivAt_integral_convolution_right
-- name    : Auto.aux_derivativeDiagonalSquareRoot_hasDerivAt_integral_convolution_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:43.678802+00:00
-- url     : https://prove2.me/theorems/6c7cf4ea-aa81-413a-bd7a-700c8714c38f
-- title:
--   Auto: aux derivative Diagonal Square Root has Deriv At integral convolution right
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_differentiable`, this differentiates a noncompact scalar
--   convolution using an integrable Gaussian majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9275-L9323
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9275-L9323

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

theorem Auto.aux_derivativeDiagonalSquareRoot_hasDerivAt_integral_convolution_right
    (f g : ℝ → ℝ) (x A B : ℝ) (hf : Integrable f)
    (hg : Continuous g)
    (hgBound : ∀ z : ℝ, |g z| ≤ A)
    (hgDeriv : ∀ z : ℝ, HasDerivAt g (deriv g z) z)
    (hgDerivBound : ∀ z : ℝ, |deriv g z| ≤ B) :
    Integrable (fun y : ℝ => f y * deriv g (x - y)) ∧
      HasDerivAt (fun z : ℝ => ∫ y : ℝ, f y * g (z - y))
        (∫ y : ℝ, f y * deriv g (x - y)) x := by sorry
