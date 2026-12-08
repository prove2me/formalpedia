-- Prove2me | Theorems.hex_94.hex_3b.Thm_TCS500_Atlas_TCS7263
-- name    : TCS500.Atlas.TCS7263
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:39.886409+00:00
-- url     : https://prove2.me/theorems/943b09b8-a96b-59f6-adc8-4e05926cf1ee
-- title:
--   Linear-time directed shortest paths with nonnegative real weights (TCS-7263)
-- statement:
--   Do there exist an integer word-size constant $B\ge3$, an absolute constant $K>0$, and one uniform deterministic comparison-addition RAM algorithm that, on every explicitly given simple directed graph with $n\ge2$ vertices and $m$ arcs of arbitrary nonnegative real lengths, and every specified source vertex, outputs all exact source distances within $K(n+m)$ instructions? The model below charges control, memory access, preprocessing and output as well as operations on real values.
--
--   The graph has vertex set $[n]=\{1,\ldots,n\}$, no loops and at most one arc for each ordered pair of distinct vertices; opposite arcs are allowed. Input consists of $n,m$, a source $s\in[n]$, and an arbitrary-order explicit list of all arcs, each with its two integer endpoints and one exact real length $w_e\ge0$. There is no bound on real magnitudes or rationality. Zero lengths, zero-length cycles, disconnected graphs and vertices unreachable from the source are allowed.
--
--   A directed walk from $s$ to $v$ follows arcs in their given directions and has length equal to the sum of their lengths. The empty walk has length zero. For a reachable vertex, its distance is the minimum of these lengths; nonnegative weights allow repeated vertices to be removed without increasing length, so a minimum is attained by a simple path, or by the empty path when $v=s$. An unreachable vertex has distance $+\infty$. The output is an array indexed by $[n]$, containing each exact finite distance or a distinct infinity marker. No sorted order of distances is requested, and an unevaluated implicit distance expression is not the output.
--
--   The machine has integer control words of $w=B\lceil\log_2(n+2)\rceil$ bits and separately typed exact-real cells. Integer addresses must fit a word. An instruction can read or write one cell, copy a value, compare values of the same type and branch. Integer instructions also include Boolean operations, logical shifts, addition, subtraction and multiplication modulo $2^w$, and quotient or remainder by a nonzero word. A shift by at least $w$ returns zero. Multiword computations pay for their constituent instructions.
--
--   Real instructions are copying, comparison, addition and subtraction, each of unit cost. Finitely many rational program constants are allowed. There is no real multiplication or division, rounding, floor, access to digits or bits, or conversion of an input-dependent real value to an integer. Real values cannot serve as addresses. Integer instructions cannot inspect real encodings. The saved subtraction convention can be represented with pairs of sums and comparisons of such pairs; it does not supply multiplication or encoding access. The infinity output is a separate tag and is not treated as a real operand.
--
--   One finite program and the constants $B,K$ work for all $n,m,s$, graphs and real inputs. There are no random bits, advice strings, precomputed input-dependent tables or free oracles. Every executed instruction counts, including graph preprocessing, initialization of working storage, control and address arithmetic, and writing the $n$ outputs. Table construction is charged. Time is worst-case over all inputs, and includes every operation needed to choose the next real comparison or sum; bounding only the number of real arithmetic operations is insufficient. The algorithm must halt correctly on every allowed input. The linear bound is uniform over real edge values and graph density.
--
--   Give a complete mathematically correct Lean-checked proof of existence of a program and constants with the stated all-input bound, or prove its logical negation in exactly this model. A one-sided improvement above linear time, a result only for undirected graphs or integer weights, or a bound that excludes control and preprocessing time does not suffice. A conditional lower bound establishes only its conditional conclusion unless the condition is also proved.
-- source:
--   TCS-7263, Linear-time directed shortest paths with nonnegative real weights, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7263. Ran Duan; Jiayi Mao; Xiao Mao; Xinkai Shu; Longhui Yin Breaking the Sorting Barrier for Directed Single-Source Shortest Paths, Main deterministic theorem and comparison-addition model. https://arxiv.org/abs/2504.17033. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/RealMachines.lean (Atlas500.GroupC.TCS7263).

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

theorem TCS500.Atlas.TCS7263 :
    Atlas500.GroupC.TCS7263 := by sorry
