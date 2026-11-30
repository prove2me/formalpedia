-- Prove2me | Theorems.hex_cf.hex_94.Thm_Auto_aux_diagonalSquareRoot_complexRepresentation
-- name    : Auto.aux_diagonalSquareRoot_complexRepresentation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:00.110132+00:00
-- url     : https://prove2.me/theorems/cf9442b8-d4ba-434a-92bb-c732911b1c0e
-- title:
--   Auto: aux diagonal Square Root complex Representation
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this is the complex-valued Fourier-convolution representation of the
--   diagonal square-root kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8037-L8186
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8037-L8186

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

theorem Auto.aux_diagonalSquareRoot_complexRepresentation {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) :
    let σ : ℝ := t₀ * (Real.sqrt 2)⁻¹
    let r : ℝ := Real.sqrt (t₁ ^ 2 - t₀ ^ 2)
    FourierTransformInv.fourierInv
        (fun ξ : ℝ => (diagonalSquareRootFrequency t₀ t₁ ξ : ℂ)) =
      (fun x : ℝ => (gaussianRescale σ x : ℂ)) -
        ((fun x : ℝ => (gaussianRescale σ x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          fun x : ℝ => (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * x)) := by sorry
