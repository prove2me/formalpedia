-- Prove2me | Theorems.hex_9e.hex_3c.Thm_Auto_aux_gaussianEstimate_sum_bound
-- name    : Auto.aux_gaussianEstimate_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:15.545627+00:00
-- url     : https://prove2.me/theorems/9e3c6ed9-5ad0-5dd9-b0d1-36aa14062485
-- title:
--   Auto: aux gaussian Estimate sum bound
-- statement:
--   The Auto construction uses the aux gaussian Estimate sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10993-L11005
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10993-L11005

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

theorem Auto.aux_gaussianEstimate_sum_bound (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1),
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) *
        (2 : ℝ) ^ (n - 2 * k) * Real.pi ^ (n - k) ≤
      ((n / 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n ^ 2 + 3 * n) := by sorry
