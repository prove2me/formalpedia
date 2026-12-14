-- Prove2me | Theorems.hex_cd.hex_15.Thm_Kakeya_sum_Ico_f_sub_le
-- name    : Kakeya.sum_Ico_f_sub_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:40:30.866677+00:00
-- url     : https://prove2.me/theorems/cd15663f-0e7d-5b7a-ae1a-d21f9229ae00
-- title:
--   sum Ico f sub le — A general reindexing: the "right half" of a distance sum is dominated by `∑_{k ∈ Icc 1 N}`
-- statement:
--   A general reindexing: the "right half" of a distance sum is dominated by `∑_{k ∈ Icc 1 N}`.
--
--   **Formalization Note** This is the `Kakeya.sum_Ico_f_sub_le` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/RowSum.lean`, lines 151–171. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

lemma Kakeya.sum_Ico_f_sub_le (i N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc 1 N, 0 ≤ f k) :
    ∑ j ∈ Finset.Ico (i + 1) N, f (j - i) ≤ ∑ k ∈ Finset.Icc 1 N, f k := by sorry
