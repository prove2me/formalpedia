-- Prove2me | Theorems.hex_4e.hex_36.Thm_TCS500_Atlas_TCS6660
-- name    : TCS500.Atlas.TCS6660
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:09.346523+00:00
-- url     : https://prove2.me/theorems/4e367cea-c5e1-55ea-9e87-7611947ac364
-- title:
--   Polynomial kernel for Edge Multiway Cut (TCS-6660)
-- statement:
--   Does undirected Edge Multiway Cut, parameterized only by the allowed number $k$ of edge deletions, admit a randomized polynomial kernel? Specifically, do there exist a uniform randomized algorithm $R$ and positive integers $C,a,b$ such that for every explicitly encoded instance $I=(G,T,k)$ of length $N$, on every random tape $R$ halts within $C(N+1)^a$ steps and outputs a well-formed instance $I'=(G',T',k')$ of the same problem with
--
--
--   $$
--   |I'|\le C(k+1)^b,\qquad k'\le C(k+1)^b,
--   $$
--
--
--   and
--
--
--   $$
--   \Pr_R[I\text{ is a yes-instance}\ \Longleftrightarrow\ I'\text{ is a yes-instance}]\ge2/3?
--   $$
--
--
--   A yes-instance has a set of at most $k$ edges whose removal leaves no connected component containing two terminals. The number of terminals is unbounded and is not an extra parameter. The constants, including the exponent $b$, must be independent of $|T|$.
--
--   An input graph is a finite undirected unweighted loopless multigraph $G=(V,E)$. Vertices are labeled $1,\ldots,n$; edges are an explicitly listed sequence of unordered pairs of distinct vertices. Parallel edges are distinct listed objects, each costing one deletion. The terminal set $T\subseteq V$ consists of distinct designated vertices. The budget $k\ge0$ is an integer in binary. Encode $n$ in unary, the edge-list length and endpoints in a self-delimiting binary format, the terminal set as an $n$-bit membership vector, and $k$ in self-delimiting binary. The total encoding length $N$ includes every listed edge, vertex and terminal and the budget. The output uses the same format; succinct circuits, binary edge multiplicities and binary weights are not allowed.
--
--   A cut is a subset $F\subseteq E$ of edge identities with $|F|\le k$. The graph $G-F$ retains every vertex and terminal. It must contain no path between any two distinct terminals. Terminals cannot be deleted, and terminal labels carry no further pairing data: every terminal must be separated from every other. Disconnected graphs, empty graphs, zero budgets and fewer than two terminals are included. The kernel need only preserve the decision answer, not the optimum cut value or every terminal-partition cut. It may relabel vertices and change the terminal set and budget.
--
--   The multigraph convention permits the contractions used in kernelization. It does not change polynomial-kernel existence relative to explicit simple graphs: replacing every edge by its own two-edge path through a fresh nonterminal gives a simple graph of polynomial encoding size with the same minimum number of edge deletions needed to separate terminals. Either part of such a path can be deleted at unit cost, while deleting both never helps beyond deleting one.
--
--   Use a uniform multitape probabilistic Turing machine with independent fair random bits and one transition per time unit, charging for writing the output. There is no advice, oracle or separately provided preprocessing. Runtime, output-format and size guarantees hold on every random tape. The probability of preserving equivalence is at least $2/3$ for each fixed input, with two-sided error permitted. This explicitly fixes the saved card's allowance of randomized preprocessing; deterministic or one-sided-error polynomial kernels also qualify. The failure probability is not averaged over a distribution of graphs.
--
--   A polynomial kernel has size bounded solely by a fixed polynomial in $k$, even when the original graph and terminal set are much larger. A bound such as $k^{|T|+1}$ does not satisfy this condition, since its exponent changes with the input. A size bound $k^{\log^{O(1)}k}$ is quasipolynomial and is likewise insufficient. Both bounds use the full encoding length, not just the number of vertices while ignoring labels, edges or weights.
--
--   Give a complete mathematically correct Lean-checked proof or refutation of the randomized polynomial-kernel claim. A positive proof must provide the preprocessing algorithm and verify the all-tape polynomial runtime, output size and parameter bounds, and per-instance equivalence probability for arbitrary terminal sets. A negative proof must rule out every algorithm in this model. A kernel for a fixed number of terminals, a reduction to a different decision language, quasipolynomial preprocessing or output size, or a conditional exclusion relying on an unproved complexity assumption does not by itself settle the stated unconditional claim.
-- source:
--   TCS-6660, Polynomial kernel for Edge Multiway Cut, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6660. Magnus Wahlström Quasipolynomial multicut-mimicking networks and kernels for multiway cut problems, Version 3 uploaded 5 March 2021, manuscript dated 9 March 2021; introduction, Section 2, Corollaries 1–2 and 3–4. This revised constructive result strengthens the preliminary ICALP 2020 version. https://arxiv.org/abs/2002.08825v3. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Reductions.lean (Atlas500.GroupC.TCS6660).

import Definitions.hex_fe.hex_80.Def_TCS500_C_Proofs

theorem TCS500.Atlas.TCS6660 :
    Atlas500.GroupC.TCS6660 := by sorry
