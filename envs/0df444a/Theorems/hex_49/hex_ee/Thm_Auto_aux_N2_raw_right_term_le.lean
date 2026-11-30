-- Prove2me | Theorems.hex_49.hex_ee.Thm_Auto_aux_N2_raw_right_term_le
-- name    : Auto.aux_N2_raw_right_term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:12.436293+00:00
-- url     : https://prove2.me/theorems/49ee9953-7120-4d30-8915-57db8f375534
-- title:
--   Auto: aux N2 raw right term le
-- statement:
--   The Auto construction uses the aux N2 raw right term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12245-L12271
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12245-L12271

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

theorem Auto.aux_N2_raw_right_term_le (x : Fin (OrderedFinpartition.atomic 1).length) :
    let summand : OrderedFinpartition 2 → ℝ := fun c =>
      C_derivativeEstimateForG c.length *
        (∏ j, C_gaussianBumpDecay (c.partSize j) 4)
    summand ((OrderedFinpartition.extendEquiv 1)
      ⟨OrderedFinpartition.atomic 1, some x⟩) ≤ 9 * 45600 := by sorry
