-- Prove2me | Theorems.hex_cb.hex_86.Thm_Auto_aux_gaussianEstimate_coeff_odd_succ
-- name    : Auto.aux_gaussianEstimate_coeff_odd_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:12.787186+00:00
-- url     : https://prove2.me/theorems/cb86836c-f0c2-49f1-a312-a58abe9d6525
-- title:
--   Auto: aux gaussian Estimate coeff odd succ
-- statement:
--   For `Auto.gaussianEstimate`, this is the coefficient
--    recurrence for an odd
--   derivative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10097-L10147
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10097-L10147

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

theorem Auto.aux_gaussianEstimate_coeff_odd_succ (q j : ℕ) (hj : j < q) :
    aux_gaussianEstimate_coeff (2 * q + 1) (j + 1) =
      2 * Real.pi * aux_gaussianEstimate_coeff (2 * q) (j + 1) +
        aux_gaussianEstimate_coeff (2 * q) j * ((2 * q - 2 * j : ℕ) : ℝ) := by sorry
