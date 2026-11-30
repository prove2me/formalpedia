-- Prove2me | Theorems.hex_73.hex_b9.Thm_Auto_aux_gaussianEstimate_sum_range_odd_reindex
-- name    : Auto.aux_gaussianEstimate_sum_range_odd_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:20.594418+00:00
-- url     : https://prove2.me/theorems/73b99b9f-9bbc-4e97-a94a-916949737b84
-- title:
--   Auto: aux gaussian Estimate sum range odd reindex
-- statement:
--   For `Auto.gaussianEstimate`, this reindexes the finite sum in
--    the odd derivative
--   recurrence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10154-L10168
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10154-L10168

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

theorem Auto.aux_gaussianEstimate_sum_range_odd_reindex (q : ℕ) (A B C : ℕ → ℝ)
    (hzero : B 0 = A 0)
    (hinner : ∀ j : ℕ, j < q → B (j + 1) = A (j + 1) + C j)
    (htop : C q = 0) :
    ∑ l ∈ Finset.range (q + 1), B l =
      (∑ j ∈ Finset.range (q + 1), A j) + ∑ j ∈ Finset.range (q + 1), C j := by sorry
