-- Prove2me | Theorems.hex_b6.hex_2d.Thm_Kakeya_sum_Icc_sub_le
-- name    : Kakeya.sum_Icc_sub_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:40:18.624828+00:00
-- url     : https://prove2.me/theorems/b62d7b61-4740-5e3c-b55a-2577a8c0709e
-- title:
--   sum Icc sub le — `∑_{k ∈ Icc 1 N} 1/(N - k) ≤ ∑_{k ∈ Icc 1 N} 1/k`
-- statement:
--   `∑_{k ∈ Icc 1 N} 1/(N - k) ≤ ∑_{k ∈ Icc 1 N} 1/k`.
--
--   **Formalization Note** This is the `Kakeya.sum_Icc_sub_le` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/RowSum.lean`, lines 182–210. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

lemma Kakeya.sum_Icc_sub_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - (k : ℝ))⁻¹ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by sorry
