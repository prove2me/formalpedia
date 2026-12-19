-- Prove2me | Theorems.hex_6d.hex_67.Thm_SimpleGraph_isSubgraphDegenerate_of_connected_of_exists_degree_lt
-- name    : SimpleGraph.isSubgraphDegenerate_of_connected_of_exists_degree_lt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:04.380014+00:00
-- url     : https://prove2.me/theorems/6d6748ee-4e43-5fe3-9b78-f3d47b58ce54
-- title:
--   Connected graphs with a low-degree vertex are degenerate
-- statement:
--   A finite connected graph with maximum degree at most $k$ and some vertex of degree less than $k$ is $(k-1)$-subgraph-degenerate.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L663-L683

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.isSubgraphDegenerate_of_connected_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k)
    (hlt : ∃ v, G.degree v < k) : G.IsSubgraphDegenerate (k - 1) := by sorry
