-- Prove2me | Theorems.hex_80.hex_09.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridPaidLevelClock
-- name    : Renaud2019.Parisian.Bridges.m4FiniteGridPaidLevelClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:05:56.563865+00:00
-- url     : https://prove2.me/theorems/8009eede-3fe3-57eb-8041-dc413a11de8c
-- title:
--   Finite grid paid level clock
-- statement:
--   The strict payment-level clock of a finite atomic grid record is the first eligible node whose cumulative payment exceeds that level.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- The strict payment-level clock of a finite atomic grid record is the
first eligible node whose cumulative payment exceeds that level. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteGridPaidLevelClock (g : ℕ → ℝ≥0) (hg : StrictMono g) (d B : ℕ → ℝ) (N : ℕ)
    (hB : ∀ j, (∑ i ∈ Finset.range (j+1), d i) = B j) (y : ℝ) (hy : 0 ≤ y) :
    let A (t : ℝ≥0) := ∑ j ∈ Finset.range N, if g j ≤ t then d j else 0
    (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)) =
      (⨅ (j : ℕ) (_ : j < N ∧ y < B j), (g j:ℝ≥0∞)) := by sorry
