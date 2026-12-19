-- Prove2me | Theorems.hex_5d.hex_41.Thm_SimpleGraph_exists_isDegeneracyOrdering_induce_finset
-- name    : SimpleGraph.exists_isDegeneracyOrdering_induce_finset
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:59.570328+00:00
-- url     : https://prove2.me/theorems/5d415660-5da9-5508-b0d2-639cf1041026
-- title:
--   Degeneracy orderings of finite induced subgraphs
-- statement:
--   If $G$ is $d$-subgraph-degenerate, every finite vertex set $S$ has a $d$-degeneracy ordering of the induced subgraph on $S$.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L397-L477

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V W : Type*}

theorem SimpleGraph.exists_isDegeneracyOrdering_induce_finset {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ ord : Fin n ≃ (S : Set V), (G.induce (S : Set V)).IsDegeneracyOrdering d ord := by sorry
