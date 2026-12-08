-- Prove2me | Theorems.hex_bd.hex_ae.Thm_TCS500_Atlas_TCS3263
-- name    : TCS500.Atlas.TCS3263
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:13.083769+00:00
-- url     : https://prove2.me/theorems/bdae7cc9-3279-5241-830a-5628402512bd
-- title:
--   Polynomial-time minimum-total-length disjoint paths for fixed k (TCS-3263)
-- statement:
--   For every fixed integer $k\ge 3$, is there a polynomial-time algorithm that, given an undirected unweighted graph G and k prescribed terminal pairs $(s_{i},t_{i})$, outputs pairwise vertex-disjoint paths $P_{i}$ from $s_{i}$ to $t_{i}$ minimizing $\sum _{i}|E(P_{i})|$, or correctly reports that no such collection exists? Randomized algorithms with success probability at least $2/3$ on every input are admitted in this reading, consistently with the randomized $k=2$ baseline cited by the source. Polynomial degree and constants may depend on k; an FPT bound with exponent independent of k is not requested.
--
--   G is a finite simple connected undirected graph with n numbered vertices and unit length on every edge, encoded by an adjacency matrix and the terminal labels. Take the 2k terminals to be distinct; repeated endpoints across different pairs make vertex-disjointness infeasible, and a pair with $s_{i}=t_{i}$ uses the zero-edge path at that vertex and can be handled separately. A path is a sequence of distinct vertices with consecutive vertices adjacent. Vertex-disjointness includes endpoints and means $V(P_{i})\cap V(P_{j})=\varnothing$ for $i\ne j$. Pairings are fixed: connecting a source to a different pair’s target is not acceptable. Define OPT as the minimum sum of edge counts over all feasible collections and set OPT=∞ when there is none. The output consists of the k vertex sequences of an optimal collection, or an infeasibility answer. For each fixed k the algorithm is a probabilistic Turing machine, with one finite program handling all n and all inputs for that k, running in at most $C_{k}(n+1)^{c_{k}}$ steps on every random-bit sequence. Constants $C_{k},c_{k}$ are independent of n. With probability at least $2/3$ over its independent fair bits, the full output must be correct, including exact optimality. A deterministic algorithm is included as the zero-error case. The formulation asks for polynomial time for each fixed k and does not demand a uniform procedure generating these programs as k varies. The source compares this target with k-DSP, which requires every $P_{i}$ separately to have length $\operatorname{dist}_{G}(s_{i},t_{i})$. Such a collection, when it exists, has the smallest possible total length; minimum-total-length routing must also handle inputs where disjoint routes exist but no collection of individually shortest routes exists.
--
--   Establish or refute polynomial-time solvability, with the stated bounded-error allowance, for every fixed $k\ge 3$. A positive answer must output an exactly optimal collection or detect infeasibility on all inputs. A negative answer must exclude every allowed bounded-error polynomial-time algorithm for at least one fixed $k\ge3$. Any additional hypothesis used to prove this exclusion must itself be established. Hardness only when k grows with n, an FPT lower bound, approximation, or an algorithm restricted to individually shortest paths does not decide this question.
-- source:
--   TCS-3263, Polynomial-time minimum-total-length disjoint paths for fixed k, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-3263. Bentert, Matthias; Nichterlein, André; Renken, Malte; Zschoche, Philipp Using a Geometric Lens to Find k Disjoint Shortest Paths, Section 1 (undirected, unweighted, vertex-disjoint model and fixed k); Section 6, final paragraph, p. 26:13. https://doi.org/10.4230/LIPIcs.ICALP.2021.26. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Graphs.lean (AtlasA.TCS3263).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS3263 :
    AtlasA.TCS3263 := by sorry
