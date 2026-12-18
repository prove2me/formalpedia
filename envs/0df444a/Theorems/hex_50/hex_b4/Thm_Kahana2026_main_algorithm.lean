-- Prove2me | Theorems.hex_50.hex_b4.Thm_Kahana2026_main_algorithm
-- name    : Kahana2026.main_algorithm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:26:29.017486+00:00
-- url     : https://prove2.me/theorems/50b41352-bdcd-5a8b-bc13-b5adfec945b0
-- title:
--   Theorem 1: Algorithm 1 returns the first eligible welfare maximizer, and it satisfies Prop1, RRS and PO
-- statement:
--   For nonnegative additive utilities and any list containing every outcome, the scan returns some outcome c that is eligible, has maximum welfare among eligible outcomes, is preceded in the list only by eligible outcomes of strictly smaller welfare, and satisfies Prop1, RRS and Pareto optimality.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Theorem 1

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem main_algorithm {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a)
    (order : List (Outcome A)) (hall : ∀ c, c ∈ order) :
    ∃ c, algorithm u order = some c ∧ Eligible u c ∧
      (∀ b, Eligible u b → welfare u b ≤ welfare u c) ∧
      (∃ l r, order = l ++ c :: r ∧ ∀ b ∈ l, Eligible u b → welfare u b < welfare u c) ∧
      Prop1 u c ∧ RRS u c ∧ PO u c := by
  sorry

end Kahana2026
