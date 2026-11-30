-- Prove2me | Theorems.hex_d1.hex_10.Thm_PvsNP_PebbleDepthCharge_robust_cumulative_cost
-- name    : PvsNP.PebbleDepthCharge.robust_cumulative_cost
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T16:32:07.526999+00:00
-- url     : https://prove2.me/theorems/d110e7d6-ff0a-4ebb-a722-6c08eafac8f3
-- title:
--   Depth robustness lower-bounds cumulative pebbling cost
-- statement:
--   Consider a finite initial segment of a sequence of pebble sets starting empty, such that placing a new pebble at a vertex requires every predecessor to have a pebble at the preceding step. Assume every vertex has been pebbled within the segment. If deleting any set of at most e vertices leaves a directed path of d vertices, then the sum of all pebble-set sizes is greater than de. The conclusion also holds when many pebbles may be placed in a single step.
-- source:
--   Alwen, Blocki and Pietrzak, Depth-Robust Graphs and Their Cumulative Memory Complexity, Theorem 4 (EUROCRYPT 2017).

import Mathlib

open scoped BigOperators

theorem PvsNP.PebbleDepthCharge.robust_cumulative_cost {V : Type} [DecidableEq V] (pebbles : ℕ → Finset V) (edge : V → V → Prop)
    (empty : pebbles 0 = ∅)
    (legal : ∀ tick u v, edge u v → v ∈ pebbles (tick+1) →
      v ∉ pebbles tick → u ∈ pebbles tick)
    (steps last deletions : ℕ)
    (visited : ∀ v : V, ∃ tick ≤ steps, v ∈ pebbles tick)
    (robust : ∀ removed : Finset V, removed.card ≤ deletions →
      ∃ path : ℕ → V, (∀ i < last, edge (path i) (path (i+1))) ∧
        (∀ i ≤ last, path i ∉ removed)) :
    (last+1)*deletions < ∑ tick ∈ Finset.range (steps+1), (pebbles tick).card := by sorry
