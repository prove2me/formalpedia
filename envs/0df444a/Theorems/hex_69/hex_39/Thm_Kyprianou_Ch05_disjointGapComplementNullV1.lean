-- Prove2me | Theorems.hex_69.hex_39.Thm_Kyprianou_Ch05_disjointGapComplementNullV1
-- name    : Kyprianou.Ch05.disjointGapComplementNullV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:43:21.641807+00:00
-- url     : https://prove2.me/theorems/69399eb2-2de6-420f-b462-45c31cbd425f
-- title:
--   Null complement of countably many full-length disjoint gaps
-- statement:
--   Countable additivity gives the union the same finite measure as the full interval. The disjoint complement therefore has measure zero.
-- source:
--   Kyprianou (2006), Exercise 5.9; deterministic variation clock lemmas.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.disjointGapComplementNullV1
    {ι : Type} [Countable ι] (a b : ι → ℝ) (L : ℝ)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Ioo (a i) (b i))))
    (hs : ∀ i, Ioo (a i) (b i) ⊆ Icc 0 L)
    (ht : (∑' i, ENNReal.ofReal (b i - a i)) = ENNReal.ofReal L) :
    volume (Icc 0 L \ ⋃ i, Ioo (a i) (b i)) = 0 := by sorry
