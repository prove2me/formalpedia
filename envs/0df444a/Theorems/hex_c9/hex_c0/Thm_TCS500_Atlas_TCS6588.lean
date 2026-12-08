-- Prove2me | Theorems.hex_c9.hex_c0.Thm_TCS500_Atlas_TCS6588
-- name    : TCS500.Atlas.TCS6588
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:04.42249+00:00
-- url     : https://prove2.me/theorems/c9c003d8-8455-5d18-b097-88e614141d7c
-- title:
--   Polylogarithmic approximation for Directed Steiner Tree (TCS-6588)
-- statement:
--   Do there exist positive integers $a,C,K,q$ and one uniform randomized classical algorithm $A$ such that, for every feasible Directed Steiner Tree instance $I$ of encoding length $N$ with $k\ge1$ terminals, every execution halts within $K(N+1)^q$ bit steps and outputs a feasible arc subset $F$, and
--
--
--   $$
--   \Pr\!\left[c(F)\le a\bigl(\log_2(k+2)\bigr)^C\operatorname{OPT}(I)\right]\ge\frac23?
--   $$
--
--
--   The probability is over the algorithm’s internal randomness, separately for each input. The graph is arbitrary and directed, with exactly represented nonnegative rational arc costs. All four constants and the program must be independent of the instance.
--
--   Instance. The vertex set is $V=[n]=\{1,\ldots,n\}$, where $n\ge2$. A finite list of $m$ indexed arcs specifies their tails and heads in $V$; different indices denote different arcs even when their endpoints coincide. Loops and parallel arcs are allowed. The root is $r\in V$, and the terminal set is $T\subseteq V\setminus\{r\}$, with $k=|T|\ge1$. Every arc $e$ has cost $c_e=u_e/v_e$, where $u_e$ is a nonnegative integer and $v_e$ a positive integer, both supplied in binary. Zero costs and arbitrarily long cost descriptions are allowed. There is no planarity, acyclicity, degree, treewidth, depth or metric promise.
--
--   Reachability and feasibility. A directed path follows arc orientations from its first vertex to its last; it may be taken without repeated vertices. The input is promised feasible: every terminal is reachable from $r$. A feasible output is a subset $F\subseteq E$ of arc indices such that the subgraph $(V,F)$ has a directed $r$-to-$t$ path for every $t\in T$. Nonterminal vertices may be used freely as intermediate vertices. Arc cost is paid once, regardless of how many terminal paths use it:
--
--
--   $$
--   c(F)=\sum_{e\in F}c_e,\qquad\operatorname{OPT}(I)=\min\{c(F):F\subseteq E\text{ is feasible}\}.
--   $$
--
--
--   The minimum exists because there are finitely many subsets and at least one is feasible. It may equal zero. The name “tree” does not impose an additional output-syntax condition: a feasible directed subgraph qualifies. Nonnegative costs also permit deletion of redundant arcs to obtain a rooted outward branching without increasing cost. Terminals are not required to be leaves.
--
--   Encoding and size. The graph, root, terminal list and every arc cost are explicit. One fixed encoding lists $n,m,r,k$, all vertex labels $1,\ldots,n$, the $k$ distinct terminal labels in increasing order, and, for each indexed arc in order, its tail, head, numerator and denominator. Encode each nonnegative integer by its binary expansion preceded by its length in unary and a zero delimiter; the expansion of zero is the single bit zero. Let $N$ be the total bit length. In particular $N\ge n$, and every bit of every cost contributes to $N$. Output identifies the selected arc indices, or equivalently their $m$-bit indicator vector.
--
--   Computation and randomness. Use an ordinary uniform multitape Turing machine with a finite program, read-only input, initially blank work tapes and a write-only output tape. A step reads and updates a constant number of tape symbols and moves each head by at most one cell; a random step additionally supplies one independent fair bit. Reading the input, writing the entire solution, exact rational arithmetic and all preprocessing count in the bit time. No nonuniform advice, free optimization oracle, supplied fractional solution or unit-cost exact-real operation is available. The required bound holds for every random bit sequence, not just on average.
--
--   Guarantee. On each feasible input, every execution must return a feasible subset; on an event of probability at least $2/3$, its cost must also satisfy the displayed ratio. On other executions the cost may be larger but feasibility is still required. When $\operatorname{OPT}=0$, the successful output must have cost zero; an additive positive error is not allowed. The $k+2$ convention makes the factor defined and positive also at one terminal. Choosing positive integer constants rather than arbitrary real constants at least one does not change existence, since the logarithm is greater than one and rounding constants upward only relaxes the bound. No behavior is prescribed on malformed encodings; infeasible well-formed instances may be detected and reported in polynomial time before applying the feasible-instance algorithm.
--
--   Give a complete mathematically correct proof checked in Lean of the existence claim or its negation. For a positive answer, specify an algorithm and fixed constants, and prove its bit running time on every execution, feasibility of every output, and the per-instance probability and cost bound throughout the full class. The proof must account for binary rational costs and zero optimum. A procedure with a variable time exponent depending on $k$, or with uncharged access to a special fractional solution, does not meet the statement.
--
--   A negative answer must rule out every fixed power $C$ of $\log_2(k+2)$, every factor $a$, every polynomial time bound and every permitted randomized program. For example, for every uniformly polynomial-time program that always returns feasible outputs and for every $a,C$, it suffices to prove the existence of a feasible instance on which the probability of the requested ratio is less than $2/3$. A lower bound for deterministic programs alone is insufficient. A conditional hardness theorem must identify its unproved assumptions and does not by itself give an unconditional negative answer.
--
--   A polylogarithmic ratio in quasipolynomial time, an $O(k^{\varepsilon})$ ratio for each separately fixed $\varepsilon>0$, a theorem for planar graphs, or an integrality gap for one chosen relaxation is partial progress. Hardness below a particular logarithmic power leaves larger fixed powers possible. Expected-time or expected-cost analyses must be converted into the stated execution-time and success guarantees in the checked proof; they cannot simply replace those requirements.
-- source:
--   TCS-6588, Polylogarithmic approximation for Directed Steiner Tree, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6588. Moses Charikar; Chandra Chekuri; To Yat Cheung; Zuo Dai; Ashish Goel; Sudipto Guha; Ming Li Approximation Algorithms for Directed Steiner Problems, Journal of Algorithms 33(1), 73–91, October 1999; full primary PDF abstract and introductory model checked; SODA 1998 precursor. Author bibliography correction and STOC 2019 first-page footnote replace the original quasipolynomial log-squared claim by log-cubed; polynomial O(k^epsilon) frontier is retained https://chekuri.web.engr.illinois.edu/pub.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Reductions.lean (Atlas500.GroupC.TCS6588).

import Definitions.hex_fe.hex_80.Def_TCS500_C_Proofs

theorem TCS500.Atlas.TCS6588 :
    Atlas500.GroupC.TCS6588 := by sorry
