-- Prove2me | Theorems.hex_5d.hex_ad.Thm_Auto_aux_derivativeDiagonalSquareRoot_hasDerivAt
-- name    : Auto.aux_derivativeDiagonalSquareRoot_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:41.168334+00:00
-- url     : https://prove2.me/theorems/5dad9561-155c-4be1-a168-71c8ba2b0c75
-- title:
--   Auto: aux derivative Diagonal Square Root has Deriv At
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_differentiable`, this differentiates the diagonal square-root
--   representation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9539-L9569
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9539-L9569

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

theorem Auto.aux_derivativeDiagonalSquareRoot_hasDerivAt {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (x : ℝ) :
    HasDerivAt (diagonalSquareRoot t₀ t₁)
      (deriv (gaussianRescale (t₀ * (Real.sqrt 2)⁻¹)) x -
        ∫ y : ℝ, gaussianRescale (t₀ * (Real.sqrt 2)⁻¹) y *
          deriv (aux_diagonalSquareRoot_rhoScale (Real.sqrt (t₁ ^ 2 - t₀ ^ 2))) (x - y)) x := by sorry
