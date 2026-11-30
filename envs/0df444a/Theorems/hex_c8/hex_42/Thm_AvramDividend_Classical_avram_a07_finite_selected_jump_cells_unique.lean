-- Prove2me | Theorems.hex_c8.hex_42.Thm_AvramDividend_Classical_avram_a07_finite_selected_jump_cells_unique
-- name    : AvramDividend.Classical.avram_a07_finite_selected_jump_cells_unique
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:16:40.845134+00:00
-- url     : https://prove2.me/theorems/c842ad2c-4f3c-5bc7-8e28-073f6a9e5b35
-- title:
--   Finite selected jumps eventually occupy distinct refining grid cells
-- statement:
--   Select one right-closed mesh cell for each positive selected jump time, including the stopped terminal time. Shrinking mesh width is eventually smaller than every positive pairwise separation in the finite set, so the selected cells are distinct.
-- source:
--   Protter (2005), Chapter II, Theorem 32, general jump case; finite jump selection and mesh isolation.

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
open Set Filter
open scoped Topology
noncomputable section

theorem AvramDividend.Classical.avram_a07_finite_selected_jump_cells_unique (g : ℕ → ℕ → ℝ) (T : ℝ)
    (hg : ∀ m, Monotone (g m))
    (hstart : ∀ m, g m 0 = 0) (hend : ∀ m, g m (m+1) = T)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hwidth : ∀ m i, i ∈ Finset.range (m+1) → g m (i+1)-g m i ≤ δ m)
    (A : Finset ℝ) (hA : ∀ t ∈ A, t ∈ Ioc 0 T) :
    ∀ᶠ m in atTop, ∃ f : ℝ → ℕ,
      (∀ t ∈ A, f t ∈ Finset.range (m+1) ∧ t ∈ Ioc (g m (f t)) (g m (f t+1))) ∧
      Set.InjOn f (A : Set ℝ) := by sorry
