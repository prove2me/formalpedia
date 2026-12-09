-- Prove2me | Theorems.hex_bf.hex_ab.Thm_Noba2021_Bridges_alternatingHalfOpenCover
-- name    : Noba2021.Bridges.alternatingHalfOpenCover
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:52:24.453158+00:00
-- url     : https://prove2.me/theorems/bfab242b-1185-5ce2-bc87-593d8abb4027
-- title:
--   Half-open partition from interlacing extended clocks
-- statement:
--   Local finiteness ensures every nonnegative time is before the first upper encounter or in one of the half-open alternating episodes. Each phase family consists of disjoint intervals.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.alternatingHalfOpenCover (U D : ℕ → WithTop ℝ≥0)
    (h : ∀ i, U i ≤ D i ∧ D i ≤ U (i+1))
    (hf : ∀ u : ℝ≥0, ∃ i, (u:WithTop ℝ≥0)<U i) :
    let A (i : ℕ) := {u : ℝ≥0 | U i≤u ∧ (u:WithTop ℝ≥0)<D i}
    let B (i : ℕ) := {u : ℝ≥0 | D i≤u ∧ (u:WithTop ℝ≥0)<U (i+1)}
    let E := {u : ℝ≥0 | (u:WithTop ℝ≥0)<U 0}
    E ∪ (⋃ i, A i) ∪ (⋃ i, B i)=univ ∧
    Pairwise (Disjoint on A) ∧ Pairwise (Disjoint on B) := by sorry
