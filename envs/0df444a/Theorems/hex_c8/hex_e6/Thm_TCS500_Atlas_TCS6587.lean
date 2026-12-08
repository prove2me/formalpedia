-- Prove2me | Theorems.hex_c8.hex_e6.Thm_TCS500_Atlas_TCS6587
-- name    : TCS500.Atlas.TCS6587
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:23.293762+00:00
-- url     : https://prove2.me/theorems/c8e61faa-df5b-5512-b61d-89f621430484
-- title:
--   Constant-factor approximation for Densest k-Subgraph (TCS-6587)
-- statement:
--   Does Densest $k$-Subgraph have a deterministic polynomial-time constant-factor approximation on all explicitly given finite simple undirected unweighted graphs?
--
--   For $n\ge1$, write $[n]=\{1,\ldots,n\}$. If $G=([n],E)$ and $1\le k\le n$, define
--
--
--   $$
--   e_G(S)=|\{\{u,v\}\in E:u,v\in S\}|,\qquad \operatorname{OPT}(G,k)=\max_{\substack{T\subseteq[n]\\|T|=k}}e_G(T).
--   $$
--
--
--   The proposition is that there exist one real constant $C\ge1$, positive integer constants $D,d$, and one deterministic multitape Turing machine $A$ such that, on every encoded input of length $L$, $A$ halts within $D(L+1)^d$ bit steps, and on every valid $(G,k)$ it outputs an explicitly represented set $S\subseteq[n]$ satisfying
--
--
--   $$
--   |S|=k\qquad\text{and}\qquad C\,e_G(S)\ge\operatorname{OPT}(G,k).
--   $$
--
--
--   The same algorithm, constants and polynomial clock must work for all $n,G,k$.
--
--   The graph has exactly the labelled vertices $[n]$, including isolated vertices. Each edge is an unordered pair of distinct vertices, with no repetitions, loops, weights or directions. Its input is $U(n)U(k)$ followed by the $n(n-1)/2$ adjacency bits in lexicographic order of pairs $(u,v)$ with $u<v$. Here $U(a)=1^\ell0b$, where $b$ is the canonical binary expansion of a nonnegative integer $a$, $\ell=|b|$, and zero uses $b=0$. The code must have precisely the indicated number of adjacency bits, with $n\ge1$ and $1\le k\le n$. Invalid encodings may be rejected; the clock applies to them too. This dense explicit encoding is polynomially equivalent to an explicit vertex-and-edge list. A succinct circuit or edge oracle is not an input representation for this card.
--
--   The output is an $n$-bit indicator vector. A one at position $i$ means vertex $i$ belongs to $S$, and exactly $k$ bits must be one. The objective counts each internal edge once. The maximum exists because the family of $k$-subsets is finite and nonempty. An estimate of the optimum without an accompanying vertex set does not satisfy the output requirement.
--
--   Running time counts ordinary bounded-symbol Turing-machine steps, including reading input, arithmetic and writing all output bits. The machine has one fixed finite program and a fixed finite number of tapes. The constants cannot depend on graph size, $k$, edge density or any promise about the input. No advice, randomness, quantum operations or uncharged oracle is supplied. A running time whose polynomial exponent increases with $k$ does not meet the clock.
--
--   The approximation is purely multiplicative and holds on every valid input, with no additive loss, input-distribution exception or probability of failure. When $\operatorname{OPT}(G,k)=0$, the inequality is automatic but the output must still be a valid $k$-set. This includes $k=1$, edgeless graphs and $n=1$. The case $k=n$ is included. The quantifier over $C$ could equivalently use a positive integer, since rounding an admissible real factor upward preserves the guarantee.
--
--   Exactly $k$ vertices is part of the target. On these feasible sets, maximizing internal edge count, average degree $2e_G(S)/k$, or edges per vertex $e_G(S)/k$ gives the same approximation ratio. If the number of selected vertices is allowed to vary, these objectives are no longer interchangeable. A guarantee for at least $k$ vertices, a special graph class, a planted input distribution or a randomized algorithm is a different statement.
--
--   Provide a complete mathematically correct proof checked in Lean of this proposition or of its full logical negation. A positive answer must specify one deterministic algorithm and universal constants, prove the global polynomial clock, and prove both exact output cardinality and the approximation inequality on every valid graph and parameter. A negative answer must exclude every such constant-factor polynomial-time algorithm. Equivalently, for every deterministic polynomial-time machine that always outputs a valid $k$-set and every fixed $C\ge1$, some valid input must satisfy $C e_G(A(G,k))<\operatorname{OPT}(G,k)$. A lower bound conditional on an unproved complexity hypothesis, or a limitation of a specified relaxation or algorithm family, does not by itself prove the full negation.
-- source:
--   TCS-6587, Constant-factor approximation for Densest k-Subgraph, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6587. Aditya Bhaskara; Moses Charikar; Eden Chlamtac; Uriel Feige; Aravindan Vijayaraghavan Detecting High Log-Densities — an \(O(n^{1/4})\) Approximation for Densest k-Subgraph, Version 1, 17 January 2010; STOC 2010, DOI 10.1145/1806689.1806718. Full PDF §1.1, informal Theorem 1.2, §4.1 deterministic combinatorial-algorithm paragraph and §4.2 Theorem 4.5. Fixed-epsilon polynomial time differs from the quarter-power endpoint. https://arxiv.org/abs/1001.2891. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Algorithms.lean (Atlas500.GroupC.TCS6587).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS6587 :
    Atlas500.GroupC.TCS6587 := by sorry
