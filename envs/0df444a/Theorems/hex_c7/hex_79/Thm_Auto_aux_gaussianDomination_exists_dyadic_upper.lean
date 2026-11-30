-- Prove2me | Theorems.hex_c7.hex_79.Thm_Auto_aux_gaussianDomination_exists_dyadic_upper
-- name    : Auto.aux_gaussianDomination_exists_dyadic_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:41.967641+00:00
-- url     : https://prove2.me/theorems/c779c664-219c-5d3a-a569-ede34989fd2a
-- title:
--   Auto: aux gaussian Domination exists dyadic upper
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    produces a dyadic scale
--   above a prescribed real number.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6419-L6423
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6419-L6423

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

theorem Auto.aux_gaussianDomination_exists_dyadic_upper (y : ℝ) :
    ∃ m : ℕ, y ≤ (2 : ℝ) ^ m := by sorry
