-- Prove2me | Theorems.hex_93.hex_6d.Thm_TCS500_Atlas_TCS7035
-- name    : TCS500.Atlas.TCS7035
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:36.058385+00:00
-- url     : https://prove2.me/theorems/936d82fa-34ea-5287-97a1-a7a4bda2e33e
-- title:
--   Single-exponential Directed Feedback Vertex Set (TCS-7035)
-- statement:
--   Do there exist a uniform deterministic algorithm and constants $A,c>0$, $d\in\mathbb N$, which decide Directed Feedback Vertex Set on every $n$-vertex directed graph and deletion budget $0\le k\le n$ within $A\,2^{ck}(n+1)^d$ bit-computation steps? The answer must be YES exactly when deleting at most $k$ vertices makes the graph acyclic. The exponential dependence is solely on the solution-size budget, and the polynomial exponent is independent of $k$.
--
--   The input digraph is $D=([n],E)$, $n\ge1$, with $E\subseteq[n]\times[n]$. Self-loops and opposite arcs are allowed; repeated copies of an arc are not represented and have no effect. A directed cycle is a sequence of distinct vertices $v_1,\ldots,v_t$, $t\ge1$, with arcs $(v_j,v_{j+1})$ for $j<t$ and $(v_t,v_1)$. Thus self-loops are cycles of length one, and opposite arcs give a cycle of length two. For $S\subseteq[n]$, the remaining graph is the induced digraph $D[[n]\setminus S]$. A feedback vertex set is a set $S$ for which this remaining digraph contains no directed cycle. Its cost is the cardinality $|S|$; no vertex weights are present. There are no promises of planarity, bounded degree, bounded treewidth, a supplied solution or bounds on cycle length. Use a deterministic multitape Turing machine with one finite program for all $n,k,D$, no advice and no random bits. A valid input consists of the prefix $1^n0$, followed by the $n^2$ adjacency bits in row-major order, followed by exactly $\ell=\lceil\log_2(n+1)\rceil$ bits encoding $k\in\{0,\ldots,n\}$ in most-significant-bit-first binary. The machine must halt and return the correct decision on every valid input. Each Turing-machine transition costs one step, including all input processing and preprocessing. No running-time condition on malformed strings is part of the target. The fixed encoding has length polynomial in $n$, so ordinary polynomial-time changes of explicit graph encoding only alter the permitted polynomial factor. The quantified constants $A,c,d$ are independent of $n,k,D$. The target is worst-case exact decision, including NO instances; it requires neither an optimal deletion set nor enumeration of all solutions.
--
--   Give a complete mathematically correct Lean-checked construction of the specified deterministic algorithm with its correctness and $A2^{ck}(n+1)^d$ worst-case bound, or a complete Lean-checked proof that no such algorithm and constants exist. A $2^{O(k\log k)}n^{O(1)}$ algorithm, an exponent depending on $k$ in the polynomial input-size factor, an approximation, or a result for restricted graph classes is insufficient for the affirmative answer. A lower bound conditional on an additional unproved hypothesis establishes only that conditional version of the negative statement.
-- source:
--   TCS-7035, Single-exponential Directed Feedback Vertex Set, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7035. Christophe Crespelle; Pål Grønås Drange; Fedor V. Fomin; Petr A. Golovach A Survey of Parameterized Algorithms and the Complexity of Edge Modification, Version 2, 18 February 2020, PDF dated 19 February; Section 3, printed pages 18–19, Open Problem 3.3 https://arxiv.org/abs/2001.06867v2. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Machines.lean (Atlas500.GroupC.TCS7035).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7035 :
    Atlas500.GroupC.TCS7035 := by sorry
