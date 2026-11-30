-- Prove2me | Theorems.hex_81.hex_0b.Thm_Auto_aux_gaussianEstimate_coeff_even_succ
-- name    : Auto.aux_gaussianEstimate_coeff_even_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:29.731992+00:00
-- url     : https://prove2.me/theorems/810b96e2-1760-42d9-9121-1ab336885e0b
-- title:
--   Auto: aux gaussian Estimate coeff even succ
-- statement:
--   For `Auto.gaussianEstimate`, this is the coefficient
--    recurrence for an even
--   derivative away from its endpoint.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10260-L10317
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10260-L10317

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

theorem Auto.aux_gaussianEstimate_coeff_even_succ (q j : ℕ) (hj : j < q) :
    aux_gaussianEstimate_coeff (2 * q + 2) (j + 1) =
      2 * Real.pi * aux_gaussianEstimate_coeff (2 * q + 1) (j + 1) +
        aux_gaussianEstimate_coeff (2 * q + 1) j * ((2 * q + 1 - 2 * j : ℕ) : ℝ) := by sorry
