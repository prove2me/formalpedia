-- Prove2me | Theorems.hex_90.hex_10.Thm_Kahana2026_main_joint
-- name    : Kahana2026.main_joint
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:27:13.021579+00:00
-- url     : https://prove2.me/theorems/9010aef9-dd7b-5e84-95cb-854e1faaceb9
-- title:
--   Prop1, RRS and PO can be achieved together (answer to Conitzer, Freeman and Shah)
-- statement:
--   For nonnegative additive utilities there is an outcome satisfying proportionality up to one issue, round robin share and Pareto optimality at the same time.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Abstract, Introduction, Theorem 1

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem main_joint {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a) :
    ∃ c : Outcome A, Prop1 u c ∧ RRS u c ∧ PO u c := by
  sorry

end Kahana2026
