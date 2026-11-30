-- Prove2me | Theorems.hex_58.hex_7c.Thm_Auto_aux_mean_rescaled_difference
-- name    : Auto.aux_mean_rescaled_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:11.724082+00:00
-- url     : https://prove2.me/theorems/587c9569-dad9-5fb3-9cd3-fb124aea57af
-- title:
--   Auto: aux mean rescaled difference
-- statement:
--   Rescale a normalized mean-value difference bound on the Fourier side.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15821-L15852
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15821-L15852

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

theorem Auto.aux_mean_rescaled_difference (N : ℕ) (Q : ℝ → ℂ) (a A : ℝ)
    (ha : 0 < a)
    (hbase : ∀ u v : ℝ,
      ‖FourierTransformInv.fourierInv Q (u + v) -
          FourierTransformInv.fourierInv Q u‖ ≤
        A * min 1 (2 * Real.pi * |v|) *
          (bracketBump (u + v) ^ N + bracketBump u ^ N))
    (x y : ℝ) :
    ‖FourierTransformInv.fourierInv (fun xi : ℝ => Q (a * xi)) (x + y) -
        FourierTransformInv.fourierInv (fun xi : ℝ => Q (a * xi)) x‖ ≤
      A * min 1 (2 * Real.pi * a⁻¹ * |y|) *
        (scaledBracketBump N a (x + y) + scaledBracketBump N a x) := by sorry
