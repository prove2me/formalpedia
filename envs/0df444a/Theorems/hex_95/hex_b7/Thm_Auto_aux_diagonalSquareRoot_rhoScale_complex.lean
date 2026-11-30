-- Prove2me | Theorems.hex_95.hex_b7.Thm_Auto_aux_diagonalSquareRoot_rhoScale_complex
-- name    : Auto.aux_diagonalSquareRoot_rhoScale_complex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:56.838244+00:00
-- url     : https://prove2.me/theorems/95b7d672-4587-4ee4-a919-f7aa00fa9c44
-- title:
--   Auto: aux diagonal Square Root rho Scale complex
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this identifies the complex scaled kernel with the real rescaling.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8200-L8205
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8200-L8205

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

theorem Auto.aux_diagonalSquareRoot_rhoScale_complex (r x : ℝ) :
    (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * x) =
      (aux_diagonalSquareRoot_rhoScale r x : ℂ) := by sorry
