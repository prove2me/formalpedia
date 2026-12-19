-- Prove2me | Theorems.hex_b2.hex_fc.Thm_SimpleGraph_IsSubgraphDegenerate_isDegenerate
-- name    : SimpleGraph.IsSubgraphDegenerate.isDegenerate
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:01.245849+00:00
-- url     : https://prove2.me/theorems/b2fc31ba-7b29-5be8-803f-e18be1291e52
-- title:
--   Subgraph-degenerate implies degenerate
-- statement:
--   On a finite vertex type, every $d$-subgraph-degenerate graph has a $d$-degeneracy ordering.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L479-L489

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V W : Type*}

theorem SimpleGraph.IsSubgraphDegenerate.isDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.IsDegenerate d := by sorry
