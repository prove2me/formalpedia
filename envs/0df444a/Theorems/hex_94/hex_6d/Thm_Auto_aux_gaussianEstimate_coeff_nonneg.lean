-- Prove2me | Theorems.hex_94.hex_6d.Thm_Auto_aux_gaussianEstimate_coeff_nonneg
-- name    : Auto.aux_gaussianEstimate_coeff_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:57:58.837685+00:00
-- url     : https://prove2.me/theorems/946ddd43-8b42-5359-98c0-5dddda1f454d
-- title:
--   Auto: aux gaussian Estimate coeff nonneg
-- statement:
--   For `Auto.gaussianEstimate`, all coefficients of the auxiliary
--    polynomial are
--   nonnegative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10501-L10504
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10501-L10504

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

theorem Auto.aux_gaussianEstimate_coeff_nonneg (n l : ℕ) :
    0 ≤ aux_gaussianEstimate_coeff n l := by sorry
