-- Prove2me | Theorems.hex_be.hex_6a.Thm_Auto_aux_faaDiBruno_ordered_product_bound
-- name    : Auto.aux_faaDiBruno_ordered_product_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:05.373014+00:00
-- url     : https://prove2.me/theorems/be6a2ca0-d133-4335-9e03-2e35b7ebe154
-- title:
--   Auto: aux faa Di Bruno ordered product bound
-- statement:
--   The Auto construction uses the aux faa Di Bruno ordered product bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11564-L11595
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11564-L11595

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

theorem Auto.aux_faaDiBruno_ordered_product_bound (N : ℕ) (c : OrderedFinpartition N)
    (t b : ℝ) (hN : 0 < N) (ht : 0 ≤ t) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∏ j, (t ^ c.partSize j * C_gaussianBumpDecay (c.partSize j) (N + 2) * b ^ (N + 2)) ≤
      (∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
        (t ^ N * b ^ (N + 2)) := by sorry
