-- Prove2me | Theorems.hex_89.hex_a1.Thm_SimpleGraph_exists_cherry_of_twoConnected
-- name    : SimpleGraph.exists_cherry_of_twoConnected
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:07.734635+00:00
-- url     : https://prove2.me/theorems/89a12c8e-b7cb-52c1-af52-452f6238c3fc
-- title:
--   A cherry in a 2-connected regular graph
-- statement:
--   A connected, 2-connected, $k$-regular, $K_{k+1}$-free graph with $k \ge 3$ has $r, x, y$ with $x, y$ non-adjacent neighbours of $r$ and $G - \{x,y\}$ connected.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L1165-L1211

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.exists_cherry_of_twoConnected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) (h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by sorry
