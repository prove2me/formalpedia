-- Prove2me | Theorems.hex_57.hex_3e.Thm_Auto_aux_gaussianEstimate_polynomial_odd_recurrence
-- name    : Auto.aux_gaussianEstimate_polynomial_odd_recurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:27.692963+00:00
-- url     : https://prove2.me/theorems/573e539d-2b28-43c3-9de6-e096cb9abcef
-- title:
--   Auto: aux gaussian Estimate polynomial odd recurrence
-- statement:
--   For `Auto.gaussianEstimate`, this is the recurrence for the
--    auxiliary polynomial at
--   an odd index.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10175-L10231
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10175-L10231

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

theorem Auto.aux_gaussianEstimate_polynomial_odd_recurrence (q : ℕ) (x : ℝ) :
    aux_gaussianEstimate_polynomial (2 * q + 1) x =
      deriv (aux_gaussianEstimate_polynomial (2 * q)) x +
        2 * Real.pi * x * aux_gaussianEstimate_polynomial (2 * q) x := by sorry
