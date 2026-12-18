-- Prove2me | Theorems.hex_a3.hex_cf.Thm_TuzaBelowEightThirds_TuzaEndToEnd_anchored_of_domains_of_max
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.anchored_of_domains_of_max
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:38.330708+00:00
-- url     : https://prove2.me/theorems/a3cf1205-eca6-5a66-be9a-b9c7ba31a597
-- title:
--   Anchoring Lemma for Pairwise Edge-Disjoint Independent Packing Domains
-- statement:
--   Let $G$ be a simple undirected graph on a vertex type $V$ with decidable equality (no finiteness assumption on $V$), and let $\{D_i\}_{i \in I}$ be a finite family of packing domains (`Domain G`) indexed by a finset $I$ over an index type $\iota$ with decidable equality. Assume that the edge supports $E(D_i)$ are pairwise disjoint for distinct $i, j \in I$, and that every triangle packing $O'$ of $G$ satisfies $|O'| \le \sum_{i \in I} q_i$, where $q_i = (D_i).\mathrm{quota}$. Then every triangle $T$ of $G$ is anchored to at least one domain, meaning it meets every packing option of that domain:
--
--   $$\exists i \in I,\ \forall P \in (D_i).\mathrm{options},\qquad E(T) \cap E(P) \neq \varnothing.$$
--
--   This theorem formalizes the anchoring principle of the method of independent local choices in Appendix A, where domains model single roots, untouched two-face positions, and touched four-face positions.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A.1 (Proposition A.1) / TuzaCore.lean

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.anchored_of_domains_of_max {G : SimpleGraph V} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (D : ι → Domain G)
    (hdisj : (I : Set ι).Pairwise (fun i j => Disjoint (D i).edges (D j).edges))
    (hmax : ∀ O', IsTrianglePacking G O' → O'.card ≤ ∑ i ∈ I, (D i).quota)
    {T : Finset V} (hT : G.IsNClique 3 T) :
    ∃ i ∈ I, ∀ P ∈ (D i).options, ¬ Disjoint (triEdges T) (packEdges P) := by sorry
