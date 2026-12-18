-- Prove2me | Theorems.hex_56.hex_27.Thm_TuzaBelowEightThirds_TuzaEndToEnd_extra_set_hits_domain_of_max
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.extra_set_hits_domain_of_max
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:45.692326+00:00
-- url     : https://prove2.me/theorems/56271015-dfc2-55b5-944b-ea183eca70c8
-- title:
--   Extra-Set Hitting Lemma for Over-Quota Packings Across Independent Domains
-- statement:
--   Let $G$ be a simple undirected graph on a vertex type $V$ with decidable equality, and let $\{D_i\}_{i \in I}$ be a finite family of pairwise edge-disjoint packing domains (`Domain G`) whose quotas bound every triangle packing of $G$: $|O'| \le \sum_{i \in I} q_i$. Fix a distinguished domain $i_0 \in I$, a finite edge set $X \subseteq \mathrm{Sym}^2(V)$, and a triangle packing $P_0$ of $G$ whose cardinality strictly exceeds the local quota ($q_{i_0} < |P_0|$) and whose edges are supported in $E(D_{i_0}) \cup X$. Then $X$ must meet every packing option of at least one other domain:
--
--   $$\exists j \in I,\ j \neq i_0 \ \wedge\ \forall P \in (D_j).\mathrm{options},\qquad X \cap E(P) \neq \varnothing.$$
--
--   This conflict lemma underpins the case analysis of four-face domains in Appendix A.1, certifying that auxiliary edge pairs enabling an over-quota local packing must already intersect the mandatory cover edges of some external domain.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.extra_set_hits_domain_of_max {G : SimpleGraph V} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (D : ι → Domain G)
    (hdisj : (I : Set ι).Pairwise (fun i j => Disjoint (D i).edges (D j).edges))
    (hmax : ∀ O', IsTrianglePacking G O' → O'.card ≤ ∑ i ∈ I, (D i).quota)
    {i0 : ι} (hi0 : i0 ∈ I)
    {X : Finset (Sym2 V)} {P0 : Finset (Finset V)}
    (hP0_pack : IsTrianglePacking G P0)
    (hP0_card : (D i0).quota < P0.card)
    (hP0_edges : packEdges P0 ⊆ (D i0).edges ∪ X) :
    ∃ j ∈ I, j ≠ i0 ∧ ∀ P ∈ (D j).options, ¬ Disjoint X (packEdges P) := by sorry
