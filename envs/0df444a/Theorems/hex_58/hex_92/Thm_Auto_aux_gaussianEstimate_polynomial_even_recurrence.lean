-- Prove2me | Theorems.hex_58.hex_92.Thm_Auto_aux_gaussianEstimate_polynomial_even_recurrence
-- name    : Auto.aux_gaussianEstimate_polynomial_even_recurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:49.050207+00:00
-- url     : https://prove2.me/theorems/5892a4fe-b23c-43e8-908f-1031958c0a13
-- title:
--   Auto: aux gaussian Estimate polynomial even recurrence
-- statement:
--   For `Auto.gaussianEstimate`, this is the recurrence for the
--    auxiliary polynomial at
--   an even index.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10358-L10415
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10358-L10415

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

theorem Auto.aux_gaussianEstimate_polynomial_even_recurrence (q : ℕ) (x : ℝ) :
    aux_gaussianEstimate_polynomial (2 * q + 2) x =
      2 * Real.pi * x * aux_gaussianEstimate_polynomial (2 * q + 1) x +
        ∑ j ∈ Finset.range (q + 1), aux_gaussianEstimate_coeff (2 * q + 1) j *
          ((2 * q + 1 - 2 * j : ℕ) : ℝ) * x ^ (2 * q + 1 - 2 * j - 1) := by sorry
