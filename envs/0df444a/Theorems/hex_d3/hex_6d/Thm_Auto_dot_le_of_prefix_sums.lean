-- Prove2me | Theorems.hex_d3.hex_6d.Thm_Auto_dot_le_of_prefix_sums
-- name    : Auto.dot_le_of_prefix_sums
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:02.62754+00:00
-- url     : https://prove2.me/theorems/d36d60bb-ff42-57e0-a823-7447f58d7045
-- title:
--   Auto: dot le of prefix sums
-- statement:
--   The summation-by-parts comparison used after sorting a supporting functional.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1323-L1359
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1323-L1359

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.dot_le_of_prefix_sums (n : ℕ) (c x b : ℕ → ℝ)
    (hc : ∀ i, i < n - 1 → c (i + 1) ≤ c i)
    (hsum : ∑ i ∈ Finset.range n, x i = ∑ i ∈ Finset.range n, b i)
    (hpref : ∀ k, k ≤ n →
      ∑ i ∈ Finset.range k, x i ≤ ∑ i ∈ Finset.range k, b i) :
    ∑ i ∈ Finset.range n, c i * x i ≤ ∑ i ∈ Finset.range n, c i * b i := by sorry
