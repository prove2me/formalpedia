-- Prove2me | Theorems.hex_5b.hex_f1.Thm_SimpleGraph_exists_isNIndepSet_of_colorable
-- name    : SimpleGraph.exists_isNIndepSet_of_colorable
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:15.832148+00:00
-- url     : https://prove2.me/theorems/5bf173f6-b63f-5fab-90ba-7ca76dacf74c
-- title:
--   A colouring gives a large independent set
-- statement:
--   If $G$ is $k$-colourable and $k(n-1) < |V|$, then $G$ has an independent set of $n$ vertices.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L1286-L1305

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.exists_isNIndepSet_of_colorable [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    (hcol : G.Colorable k) (hn : k * (n - 1) < Fintype.card V) :
    ∃ S : Finset V, G.IsNIndepSet n S := by sorry
