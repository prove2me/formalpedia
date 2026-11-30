-- Prove2me | Theorems.hex_cd.hex_07.Thm_Auto_aux_gaussianDomination_dyadic_selector
-- name    : Auto.aux_gaussianDomination_dyadic_selector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:54.211634+00:00
-- url     : https://prove2.me/theorems/cd076651-679d-4ca5-b1f2-ff6e55953cd4
-- title:
--   Auto: aux gaussian Domination dyadic selector
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    chooses the first dyadic
--   scale above a prescribed real number.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6430-L6442
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6430-L6442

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

theorem Auto.aux_gaussianDomination_dyadic_selector (y : ℝ) :
    ∃ m : ℕ, y ≤ (2 : ℝ) ^ m ∧ (m = 0 ∨ (2 : ℝ) ^ (m - 1) < y) := by sorry
