-- Prove2me | Theorems.hex_7d.hex_03.Thm_TCS500_Atlas_TCS7181
-- name    : TCS500.Atlas.TCS7181
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:29.939358+00:00
-- url     : https://prove2.me/theorems/7d038e4c-e83e-550a-b846-c38e856ad603
-- title:
--   Exact recognition of bounded clique-width (TCS-7181)
-- statement:
--   For every fixed integer $k\ge 1$, do there exist a deterministic Turing machine $A_{k}$ and constants $C_{k},c_{k}\ge 1$ such that $A_{k}$ decides whether $\operatorname{cw}(G)\le k$ for every finite simple undirected graph G in at most $C_{k}(N+1)^{c_{k}}$ steps, where N is the bit length of G’s adjacency-matrix encoding?
--
--   A k-expression is a finite expression building a labeled graph using labels from $\{1,\ldots ,k\}$. It can create one isolated vertex with a chosen label; take the disjoint union of two previously constructed labeled graphs; add all edges between the vertices labeled i and those labeled j for distinct i,j; or change every label i to j. Edge insertion leaves existing edges in place without duplicating them. Relabeling changes no edges. The two operands of a disjoint union may both be arbitrary expressions, so this is ordinary clique-width, not linear clique-width. For a nonempty graph $G, \operatorname{cw}(G)$ is the least k for which some k-expression produces a graph isomorphic to G after labels are erased. Set $\operatorname{cw}(\varnothing )=0$. The input contains $n\ge 0$ and the $n\times n$ symmetric zero-diagonal $0/1$ adjacency matrix for the graph on $\{1,\ldots ,n\}$. It contains no construction expression or promise about its width. $A_{k}$ outputs YES exactly when $\operatorname{cw}(G)\le k$ and NO otherwise, always halting with the stated worst-case bit bound. The quantifier order is $\forall k \exists A_{k},C_{k},c_{k} \forall G: k$ is fixed for each machine, and the polynomial exponent may depend on it. Each $A_{k}$ is a single finite program with no advice depending on graph size; the statement imposes no effective map from k to its program and no uniform exponent.
--
--   Prove polynomial-time exact recognition for every fixed threshold k in the model stated, or prove that for at least one fixed k the language $\{G:\operatorname{cw}(G)\le k\}$ has no deterministic polynomial-time decider. An expression with more than k labels does not establish a YES answer; failure of one construction does not establish NO. Variable-k NP-hardness, or fixed-k hardness under an unproved assumption, does not alone unconditionally refute this proposition.
-- source:
--   TCS-7181, Exact recognition of bounded clique-width, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7181. Michael R. Fellows; Frances A. Rosamond; Udi Rotics; Stefan Szeider Clique-width is NP-complete, SIAM Journal on Discrete Mathematics 23(2), 2009. Author PDF read: Introduction and Theorem 2, §2.1 definitions, and §8 Open Questions, especially Questions 2–3. https://www.ac.tuwien.ac.at/files/pub/FellowsRosamondRoticsSzeider09.pdf. Hardness is for variable k; fixed-k recognition and FPT recognition are listed separately. https://doi.org/10.1137/070687256. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Structure.lean (Atlas500.GroupC.TCS7181).

import Definitions.hex_7b.hex_22.Def_TCS500_C_Algorithms

theorem TCS500.Atlas.TCS7181 :
    Atlas500.GroupC.TCS7181 := by sorry
