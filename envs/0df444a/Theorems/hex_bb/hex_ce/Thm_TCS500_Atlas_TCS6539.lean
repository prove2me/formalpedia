-- Prove2me | Theorems.hex_bb.hex_ce.Thm_TCS500_Atlas_TCS6539
-- name    : TCS500.Atlas.TCS6539
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:33.827813+00:00
-- url     : https://prove2.me/theorems/bbceb282-b7b4-5109-ba3a-7489bb545ad5
-- title:
--   Almost-linear triangle detection (TCS-6539)
-- statement:
--   Does one uniform classical randomized word-RAM algorithm exist that, for every finite simple undirected graph with $n$ vertices and $m$ edges given by explicit adjacency lists, returns whether a triangle exists with probability at least $2/3$, while every execution takes at most $(n+m+2)^{1+o(1)}$ word instructions? The running-time guarantee must cover all graph densities, all valid adjacency-list orders and every random tape.
--
--   Let $n\ge0$, $V=\{1,\ldots,n\}$, and let $E$ be a set of unordered pairs of distinct elements of $V$. Set $m=|E|$. There are no loops or multiple edges. A triangle is a set $\{u,v,z\}$ of three distinct vertices for which all three pairs are edges. The output is YES exactly when such a set exists, and NO otherwise; the algorithm need not output a witness or list triangles.
--
--   The input supplies $n,m$, an array of $n+1$ list offsets, and a contiguous array of $2m$ vertex labels. The segment for vertex $v$ contains precisely its neighbors, in an arbitrary order. Each undirected edge occurs once in each endpoint's list. Validity of this representation is promised. Vertex labels, counts and offsets occupy single words. Thus the input occupies $O(n+m+1)$ words. Disconnected graphs and isolated vertices are allowed; graphs with fewer than three vertices are legitimate NO-instances.
--
--   The word length is
--
--
--   $$
--
--    w=\left\lceil4\log_2(n+2)\right\rceil.
--
--   $$
--
--
--   Memory consists of addressable $w$-bit words; addresses are unsigned words. Input is initially stored in its specified arrays, and other memory is initially zero. A fixed finite program may read or write one addressed word, copy a word, compare unsigned words, branch, perform bitwise Boolean operations, shift logically, add, subtract or multiply modulo $2^w$, or take the integer quotient and remainder of unsigned division by a nonzero word, at unit cost per instruction. A shift by at least $w$ positions returns zero. It may also obtain one independent uniform $w$-bit random word in one instruction. Longer integers and algebraic operations must be implemented using these instructions. There is no unit-cost arbitrary-precision arithmetic, matrix-product oracle, input-dependent advice or free precomputed table. All input access and preprocessing count toward time. The fixed word length permits the explicit graph representation at every $n$.
--
--   Precisely, set $S=n+m+2$. The algorithm must halt on every valid graph and every random tape. For every real $\varepsilon>0$, there must be an integer $S_\varepsilon$ such that, on every valid input with $S\ge S_\varepsilon$, every execution uses at most $S^{1+\varepsilon}$ instructions. The same program works for every $\varepsilon$; it does not receive $\varepsilon$ as input. This convention absorbs fixed multiplicative constants and defines the displayed almost-linear bound. Thresholds may depend on $\varepsilon$ and the program, but not on the graph, its list order or the random tape.
--
--   For each fixed input separately, the probability over internal random words of a correct YES/NO output must be at least $2/3$. There is no average-case input distribution, degree bound, forbidden-subgraph promise, triangle-count promise or restriction to combinatorial methods. Algebraic algorithms are allowed with their actual implementation cost. A deterministic algorithm is allowed as a special case.
--
--   Give a complete Lean-checked construction and proof of an algorithm satisfying the exact uniformity, word model, all-input time and per-input probability guarantees; or give a complete Lean-checked proof that no such algorithm exists in this model.
--
--   A bound with any fixed exponent greater than one is insufficient. A quadratic bound in $n$ alone need not be almost linear on sparse inputs. Restricted graph classes, counting or listing results, average-case guarantees, and conditional lower bounds do not settle the target by themselves. An expected-time or high-probability-time result needs a proved conversion to the stated all-tapes bound and success guarantee. A separate program for each exponent slack requires a justified uniform combination. The negation of this target need not supply one common positive exponent gap against every algorithm. No numerical approximation tolerance applies to the decision.
-- source:
--   TCS-6539, Almost-linear triangle detection, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6539. Amir Abboud; Virginia Vassilevska Williams Popular conjectures imply strong lower bounds for dynamic problems, 1 February 2014; abstract question 4 and Conjecture 4, expected lower-bound hypothesis with a common positive exponent https://arxiv.org/abs/1402.0054v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Word.lean (Atlas500.GroupC.WordRAM.TCS6539).

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

theorem TCS500.Atlas.TCS6539 :
    Atlas500.GroupC.WordRAM.TCS6539 := by sorry
