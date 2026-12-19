-- Prove2me | Theorems.hex_70.hex_25.Thm_conway99_packing_reduction
-- name    : conway99_packing_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:26:23.881148+00:00
-- url     : https://prove2.me/theorems/7025d821-66cb-5480-838f-f9e286efce69
-- title:
--   14-regular packing reduction for Conway 99-graph problem
-- statement:
--   Reduces the existence of Conway's 99-graph to exhibiting a 14-regular graph on 99 vertices with common-neighbor upper bounds 1 (adjacent) and 2 (non-adjacent), plus the counting implication.

import Mathlib

open SimpleGraph

theorem conway99_packing_reduction
    (h1 : ∃ G : SimpleGraph (Fin 99), (∀ x, (G.neighborSet x).ncard = 14) ∧
      ∀ x y, x ≠ y → (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1) ∧
        (¬ G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2))
    (h2 : ∀ G : SimpleGraph (Fin 99), (∀ x, (G.neighborSet x).ncard = 14) →
      (∀ x y, x ≠ y → (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1) ∧
        (¬ G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2)) →
      G.LocallyLinear ∧
        Pairwise (fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2)) :
    ∃ G : SimpleGraph (Fin 99), G.LocallyLinear ∧
      Pairwise (fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2) := by sorry
