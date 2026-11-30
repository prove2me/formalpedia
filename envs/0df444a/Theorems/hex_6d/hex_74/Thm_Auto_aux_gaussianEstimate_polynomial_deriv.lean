-- Prove2me | Theorems.hex_6d.hex_74.Thm_Auto_aux_gaussianEstimate_polynomial_deriv
-- name    : Auto.aux_gaussianEstimate_polynomial_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:20.723542+00:00
-- url     : https://prove2.me/theorems/6d744c8f-8490-5ae0-a982-c0dce13c2a98
-- title:
--   Auto: aux gaussian Estimate polynomial deriv
-- statement:
--   For `Auto.gaussianEstimate`, this differentiates the auxiliary
--    polynomial termwise.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10059-L10074
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10059-L10074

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

theorem Auto.aux_gaussianEstimate_polynomial_deriv (n : ℕ) (x : ℝ) :
    deriv (aux_gaussianEstimate_polynomial n) x =
      ∑ l ∈ Finset.range (n / 2 + 1),
        aux_gaussianEstimate_coeff n l * ((n - 2 * l : ℕ) : ℝ) *
          x ^ (n - 2 * l - 1) := by sorry
