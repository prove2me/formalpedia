-- Prove2me | Theorems.hex_9d.hex_79.Thm_TCS500_Atlas_TCS6670
-- name    : TCS500.Atlas.TCS6670
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:35.023482+00:00
-- url     : https://prove2.me/theorems/9d79fd27-c4a5-5d14-a4c5-0adc2306ac4c
-- title:
--   Polylogarithmic maintenance of the exact global minimum cut (TCS-6670)
-- statement:
--   Does there exist a uniform randomized data structure maintaining the exact global minimum-cut value of a fully dynamic simple unweighted undirected graph with polylogarithmic expected amortized update time, polylogarithmic worst-case query time and polynomial space? Precisely, is there one algorithm $A$ and fixed integers $b\ge1,c\ge0$ such that, for every fixed integer confidence parameter $a\ge1$, there is a constant $C_a\ge1$ for which the following holds? For every $n\ge2$, initialize on the empty graph on $[n]$. For every legal operation sequence $\sigma$ fixed independently of the random bits, with $U$ updates and $Q$ queries and $U+Q\le n^a$, require all of:
--
--
--   $$
--   \text{space on every execution}\le C_a n^b\text{ words},\qquad \mathbb E[T_{\rm init}+T_{\rm updates}]\le C_a\bigl(n^b+U L^c\bigr),
--   $$
--
--
--
--
--   $$
--   \text{each query takes at most }C_aL^c\text{ steps on every execution},\qquad \Pr[\text{all }Q\text{ answers equal the current }\lambda(G)]\ge1-n^{-3},
--   $$
--
--
--   where $L=\lceil\log_2(n+2)\rceil$ and the machine model and costs are defined below. The exponents $b,c$ and program are independent of $a,n,\sigma$ and all cut values; constants may depend on $a$.
--
--   The vertex set is $[n]=\{1,\ldots,n\}$, fixed throughout the sequence. Each edge is an unordered pair $\{u,v\}$ of distinct vertices and occurs at most once. A legal update inserts an absent edge or deletes a present edge. There are no loops, weights, parallel edges or vertex changes. For $\varnothing\ne S\subsetneq[n]$, put $\delta_G(S)=\{\{u,v\}\in E(G):|\{u,v\}\cap S|=1\}$ and
--
--
--   $$
--   \lambda(G)=\min_{\varnothing\ne S\subsetneq[n]}|\delta_G(S)|.
--   $$
--
--
--   Thus $0\le\lambda(G)\le n-1$, and $\lambda(G)=0$ precisely for disconnected graphs, including the initial empty graph. A query returns just this integer, not a minimizing vertex set, edge list or prescribed-terminal cut. Isolated vertices are not discarded. There is no upper bound on connectivity other than $n-1$.
--
--   The algorithm receives $n$ and $a$ at initialization. It then receives one operation at a time, represented by a query tag or an insertion/deletion tag with the two vertex indices. It is not given future operations. The external sequence is fixed in advance independently of the algorithm’s randomness, including any answers or internal state; its prefixes are legal. Correctness is simultaneous over all queries in each fixed sequence, not simultaneous over all possible sequences for one random seed. No correctness obligation is imposed on invalid update sequences. Initialization and updates must finish almost surely before the next operation is provided; the finite expectation bound applies to every legal sequence and hence to each prefix. Queries have the stated worst-case bound for every choice of random bits. Expected cost includes unsuccessful executions, not only those with correct answers.
--
--   Use a uniform word-RAM. For each fixed $a$, the word length is $w=B(a)L$ bits, where $B(a)\ge1$ is an integer determined by a fixed computable function chosen with the algorithm, independently of $n$ and the operations. Words represent unsigned integers in $\{0,\ldots,2^w-1\}$. One step may read or write a word at a word-sized address, copy a word, compare two words, branch, apply a bitwise Boolean operation, shift, add, subtract or multiply modulo $2^w$, or perform unsigned integer quotient or remainder with a nonzero divisor. A shift by at least $w$ yields zero. A random instruction returns one fresh independent uniformly distributed $w$-bit word in one step. Arithmetic requiring more than one word is charged for its word operations; there are no real-number, unbounded-integer or oracle primitives. The finite program and computable word-length rule are common to all inputs, with no nonuniform advice or free precomputed tables.
--
--   Space counts all stored words, including tables and temporary work. Initialization work, random choices, rebuilding and all other computation belong to the operation during which they occur; there is no uncharged background work. The expectation bound includes initialization once and all update work. Query work is separately bounded, so expected total time is also at most $C_a(n^b+(U+Q)L^c)$. The additive initialization allowance is polynomial, not an allowance repeated at each update. Amortization concerns the total over the supplied sequence, with no average over random input graphs. A query answer that differs from the exact integer is an error. The fixed failure bound $n^{-3}$ applies to the entire sequence of length at most $n^a$; $a$ is supplied to set the horizon and confidence, not to reveal the actual sequence.
--
--   Give a complete mathematically correct proof checked in Lean of the existence of a data structure satisfying every displayed requirement, or an unconditional proof of the negation in the same model. A positive answer must define one program and its computable word-length rule, establish fixed exponents, and prove the space, expected total update/initialization cost, worst-case query cost and joint correctness probability for every allowed parameter and oblivious sequence. A negative answer must rule out every such choice of program and exponents; a theorem conditional on a conjecture alone does not do so. An insertion-only algorithm, an approximation, a bounded-connectivity guarantee, superpolylogarithmic update time, or polylogarithmic updates accompanied by slower queries is insufficient. Lower bounds for weighted graphs or terminal cuts require a proved transfer preserving this exact model. The output is exact because the question asks for an exact-maintenance algorithm; there is no additive 1/100 approximation option.
-- source:
--   TCS-6670, Polylogarithmic maintenance of the exact global minimum cut, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6670. Antoine El-Hayek; Monika Henzinger; Jason Li Deterministic and Exact Fully-dynamic Minimum Cut of Superpolylogarithmic Size in Subpolynomial Time, arXiv:2512.13105v1, 15 December 2025; SODA 2026, 613–663, DOI 10.1137/1.9781611978971.25; Definition 1.1, Theorem 1.3 and the following maximum-cut-size discussion; deterministic amortized time https://arxiv.org/abs/2512.13105. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/RandomUpdates.lean (TCS500.Full.D.dynamicCut).

import Definitions.hex_23.hex_24.Def_TCS500_D_Strings

theorem TCS500.Atlas.TCS6670 :
    TCS500.Full.D.dynamicCut := by sorry
