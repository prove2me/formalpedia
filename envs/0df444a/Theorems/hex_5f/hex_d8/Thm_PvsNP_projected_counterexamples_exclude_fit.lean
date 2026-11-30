-- Prove2me | Theorems.hex_5f.hex_d8.Thm_PvsNP_projected_counterexamples_exclude_fit
-- name    : PvsNP.projected_counterexamples_exclude_fit
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T01:07:52.158941+00:00
-- url     : https://prove2.me/theorems/5fd8b441-955f-4015-a6a8-87ee5267e20a
-- title:
--   Projected negative samples force the full set of available coordinates
-- statement:
--   A Boolean function accepts a pending input and uses at most as many coordinates as a chosen fresh set. If every omitted fresh coordinate supplies a prior negative sample agreeing with the pending input on the support, the function cannot fit a history with opposite labels at two inputs agreeing on the fresh set.
-- source:
--   Finite support accounting for succinct history updates.

import Mathlib.Data.Finset.Card

set_option autoImplicit false

theorem PvsNP.projected_counterexamples_exclude_fit {Coordinate : Type} [DecidableEq Coordinate]
    (fresh support : Finset Coordinate) (history : Finset (Coordinate → Bool))
    (pending : Coordinate → Bool) (label evaluate : (Coordinate → Bool) → Bool)
    (sizeBound : support.card ≤ fresh.card)
    (depends : ∀ x y, (∀ i ∈ support, x i = y i) → evaluate x = evaluate y)
    (accepts : evaluate pending = true)
    (covers : ∀ f ∈ fresh, f ∉ support →
      ∃ x ∈ history, label x = false ∧ ∀ i ∈ support, x i = pending i)
    (conflict : ∃ a ∈ history, ∃ b ∈ history,
      label a ≠ label b ∧ ∀ i ∈ fresh, a i = b i) :
    ¬ (∀ x ∈ history, evaluate x = label x) := by sorry
